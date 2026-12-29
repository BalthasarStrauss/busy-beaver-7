(* CTL7D_011.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 11) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_00 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_0LB1LD_1RF---_0RC1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_0RB1RD_1LF---_0LC1LG_0LF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_01 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_0LB1LD_1RF---_0RC1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_0RB1RD_1LF---_0LC1LG_0LF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_011_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RF1LD_1LE0LE_1RB0LG_---0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LF1RD_1RE0RE_1LB0RG_---0LA_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_03 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_04 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD0RG_1RF1LE_---1LF_1LC0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0RD0LG_1LF1RE_---1RF_1RC0RF_1LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_011_05 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD0LF_1RE1RB_0RB0RE_1LC0LA_0LA---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD0LF_1RE1RB_0RB0RE_1LC0LA_1RD---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD0LF_1RE1RB_0RB0RE_1LC0LA_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
