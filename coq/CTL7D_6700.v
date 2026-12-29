(* CTL7D_6700.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6700) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6700_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA1RE_0LC0LC_0RF0RA_---0RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA1LE_0RC0RC_0LF0LA_---0LG_1LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC1RB_0RF0LA_1LB0LE_1LG0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RC1LB_0LF0RA_1RB0RE_1RG0LG_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_02 : ~halts (TM_from_str "1RB1LF_0RC0RA_0RD0RC_0RE0LG_1LF---_0LF1LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_0LD0LC_0LE0RG_1RF---_0RF1RA_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_03 : ~halts (TM_from_str "1RB1LF_0RC1RA_0LD0RB_1LE---_1LB0LA_1LD0LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_0RD0LB_1RE---_1RB0RA_1RD0RG_0RE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6700_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RB_0LE0RE_1LG0LF_1LC---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LB_0RE0LE_1RG0RF_1RC---_1RB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_05 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_0RF0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_06 : ~halts (TM_from_str "1RB1RA_0LC---_0RE0LD_1LB0LF_1RF1LB_1LG1RC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_0LE0RD_1RB0RF_1LF1RB_1RG1LC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_1LE1LF_1RD0RC_---0LC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LA1RD_1RE1RF_1LD0LC_---0RC_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_08 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0RF1LE_0RA1LD_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0LF1RE_0LA1RD_0LA1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_09 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1LD_1LA0LD_0RF0LC_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD1RD_1RA0RD_0LF0RC_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_10 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LB1RC_---1LE_1LG0LF_0LG1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RB1LC_---1RE_1RG0RF_0RG1LG_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_11 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0LE_1LC0RA_0RG0LF_0LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD0RE_1RC0LA_0LG0RF_0RE0RC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_12 : ~halts (TM_from_str "1RB1RE_1RC0RB_1RD1LC_0LA0RG_1LF0LD_---0LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1LD1RC_0RA0LG_1RF0RD_---0RE_1LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_13 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RE_1LD1LB_---0RF_1RG1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LE_1RD1RB_---0LF_1LG1LA_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6700_14 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LA0LD_0LB1LG_0RA1RE_1RA0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RA0RD_0RB1RG_0LA1LE_1LA0LE_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD1RD_0LE0RC_1RF0LD_1RB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD1LD_0RE0LC_1LF0RD_1LB0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_16 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RC1LD_1LA0LB_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LC1RD_1RA0RB_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6700_17 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_1RF1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_1LF1RD_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6700_18 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE0LD_0LC1LA_1RE0RF_1RG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE0RD_0RC1RA_1LE0LF_1LG---_0LA1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6700_19 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0LE_1RE0LE_1LD1LF_0RD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RB0RE_1LE0RE_1RD1RF_0LD0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
