(* CTL7D_6713.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6713) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1LA0LG_0RA0RA_0RA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1RA0RG_0LA0LA_0LA0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RB_1RG1LE_0LF1LE_0LC0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LB_1LG1RE_0RF1RE_0RC0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_02 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LD0RB_1LA0LD_1LB0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RD0LB_1RA0RD_1RB0LF_1LA---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6713_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA1LD_0RE0LA_---1LB_1RA0RB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA1RD_0LE0RA_---1RB_1LA0LB_1RD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0RF_1LE0LB_0LA1LF_0LE1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0LF_1RE0RB_0RA1RF_0RE1RF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_05 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RC_1RA1RF_0LG---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LC_1LA1LF_0RG---_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_06 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RC_1RF0LD_0LF1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LC_1LF0RD_0RF1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_08 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LE0RB_1LE0RF_1LA0RG_1RA---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RE0LB_1RE0LF_1RA0LG_1LA---_0LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6713_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE0LD_1LE1LC_0LF0LA_1RA---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE0RD_1RE1RC_0RF0RA_1LA---_0LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LC0RD_1RF1LA_0LF1LB_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RC0LD_1LF1RA_0RF1RB_1LA0RE_0LC---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LE_1LC0RA_0RG1LF_1LC0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1RE_1RC0LA_0LG1RF_1RC0RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6713_12 : ~halts (TM_from_str "1RB1RG_1RC1LF_0LD0LE_0RA1LC_0LD0RC_1LE1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_0RD0RE_0LA1RC_0RD0LC_1RE1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
