(* CTL7D_811.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 811) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LF_0RE1LB_1LB1RA_0LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RF_0LE1RB_1RB1LA_0RB0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RB_1LE1RA_1LB0LF_0RC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0LB_1RE1LA_1RB0RF_0LC0RE_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_02 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RA_1LF0LE_---1LC_1RB1RA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0LA_1RF0RE_---1RC_1LB1LA_0RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_03 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RA_1LF0LE_---1LC_1RB1RF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0LA_1RF0RE_---1RC_1LB1LF_0RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_04 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0RA_0LE---_1LG1LF_1LE0LF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1LD0LA_0RE---_1RG1RF_1RE0RF_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LC1RD_1RE---_1LF1LA_0LA0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RC1LD_1LE---_1RF1RA_0RA0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD---_1LE1LD_1LF1RE_1RA0LD_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD---_1RE1RD_1RF1LE_1LA0RD_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0RD_1LA1LE_1LC0LF_0LG---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD0LD_1RA1RE_1RC0RF_0RG---_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0RD_1LA1LE_1LC0LF_0LG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD0LD_1RA1RE_1RC0RF_0RG---_0LE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0RD_1LA1LE_1LC1LF_1RG---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD0LD_1RA1RE_1RC1RF_1LG---_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RA_0LE1LD_1LF0LG_1RB---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD1LA_0RE1RD_1RF0RG_1LB---_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_811_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LC0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RC0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_811_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LC0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RC0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_811_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LC1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RC1LF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_811_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RA_1RE0LF_1LD0LB_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LA_1LE0RF_1RD0RB_1RD0RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_811_15 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RA_1RE0LF_1LD0LC_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LA_1LE0RF_1RD0RC_1RD0RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_16 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RF_1LE1LA_1LF0LD_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0LD0LF_1RE1RA_1RF0RD_1LE0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_17 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LE1LE_1RB0LF_1LE0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RE1RE_1LB0RF_1RE0RE_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_18 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LF1LE_1RB0LF_1LE0LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RF1RE_1LB0RF_1RE0RE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_19 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0RF1LE_1RB0LF_1LE0LE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0LF1RE_1LB0RF_1RE0RE_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_20 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_1LA1LE_1LF1RE_0LD0LF_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_1RA1RE_1RF1LE_0RD0RF_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_21 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_1RG1LE_1RB0LF_1LE0LE_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_1LG1RE_1LB0RF_1RE0RE_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LE_0LF1LC_1RF0LC_1LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RE_0RF1RC_1LF0RC_1RA1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_811_23 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LE_1RF0LC_1LC1LC_1RA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RE_1LF0RC_1RC1RC_1LA0LD_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_811_24 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LE_1RF1LE_0LD0RC_0RB0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RE_1LF1RE_0RD0LC_0LB0LE_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
