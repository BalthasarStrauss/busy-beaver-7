(* CTL7D_2458.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2458) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RF0LD_1LE1LG_1LC0RD_1RE1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LF0RD_1RE1RG_1RC0LD_1LE1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2458_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RE0LD_1RE1LF_1RB1RA_0LA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LE0RD_1LE1RF_1LB1LA_0RA0RC_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE0LD_1LC0RD_1RE1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE0RD_1RC0LD_1LE1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_0LB0LE_0LA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_0RB0RE_0RA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1LF0LC_1LC1RA_1RA1LD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_1RF0RC_1RC1LA_1LA1RD_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2458_05 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LE_1LB1LD_0LA0RF_---1RA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1RE_1RB1RD_0RA0LF_---1LA_1LE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_0RA1LE_0RF0LF_1LE1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RC_0LA1RE_0LF0RF_1RE1RB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD---_0LE1LD_1LA1LF_0LE0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD---_0RE1RD_1RA1RF_0RE0RF_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0RA_0LE1LF_0LA0LF_1LB1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD0LA_0RE1RF_0RA0RF_1RB1RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD---_1LA0LE_1LE1LD_0RA1LF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD---_1RA0RE_1RE1RD_0LA1RF_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LA_0LE0LD_1LA0RG_0RC---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RA_0RE0RD_1RA0LG_0LC---_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_11 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_12 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RB_1LE1RA_1LF0LE_1LB0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0LB_1RE1LA_1RF0RE_1RB0RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_13 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1LA0LE_1RB1LA_0RD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1RA0RE_1LB1RA_0LD1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2458_14 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
