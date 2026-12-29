(* CTL7D_6207.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6207) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_00 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LB0LD_1LE0RD_1RA---_1LG1RE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RB0RD_1RE0LD_1LA---_1RG1LE_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_01 : ~halts (TM_from_str "1RB1RC_1LB0LC_1LD1LB_1RA0LE_0RD0RF_1RG---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0RC_1RD1RB_1LA0RE_0LD0LF_1LG---_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_02 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LD1LA_1RG1LF_0RB0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RD1RA_1LG1RF_0LB0LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LC1RA_0RE0RB_1LA---_0RA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RC1LA_0LE0LB_1RA---_0LA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1LA_0LA0LF_1LD---_1LG1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD1RA_0RA0RF_1RD---_1RG1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_05 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0LF0LA_0RC0RE_1LG0RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0RF0RA_0LC0LE_1RG0LA_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD0RB_0LE0RC_1LG1LF_1RC---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD0LB_0RE0LC_1RG1RF_1LC---_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6207_07 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RB_0LD0LE_1RA1LE_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD0LB_0RD0RE_1LA1RE_1LG0LA_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_08 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD0RB_0LE0RA_1LD1LF_0LF1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD0LB_0RE0LA_1RD1RF_0RF1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6207_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LC_0RE1RF_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RC_0LE1LF_1LA0LA_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6207_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RF0LD_0RD1LE_1RF0LC_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LF0RD_0LD1RE_1LF0RC_0LB1LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
