(* CTL7D_6518.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6518) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RA_1LE1RE_0LA0RD_1RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LA_1RE1LE_0RA0LD_1LD0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_01 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RG0RD_---1RE_1LA1RC_0LE0LA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LG0LD_---1LE_1RA1LC_0RE0RA_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_1RG1RE_1RC0RB_0RB0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA1LD_1LG1LE_1LC0LB_0LB0RE_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD1RG_1LE1LA_1RD1LE_0LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD1LG_1RE1RA_1LD1RE_0RA0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA0LC_1LF0RB_0LB0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA0RC_1RF0LB_0RB0LC_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_05 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LA0LD_1LE---_1LF0LF_1RG1RD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0RA0RD_1RE---_1RF0RF_1LG1LD_0LE0LB") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_06 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1RG_1RE0RD_1LF0LE_0RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1LG_1LE0LD_1RF0RE_0LC0RE_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_07 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1RD_0RA0RE_1RF---_1LG0LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1LD_0LA0LE_1LF---_1RG0RF_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_08 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0LC_0LC1LF_1LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0RC_0RC1RF_1RE0RG_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_09 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0LC_0LC1LF_1LE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0RC_0RC1RF_1RE1RG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RA_1LF0LE_1LD0LD_1RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LA_1RF0RE_1RD0RD_1LA1LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_11 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE0RD_1LC1RG_1RF0LF_1LE1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE0LD_1RC1LG_1LF0RF_1RE1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_12 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA1LD_1RE0LC_0RG1RF_1RA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA1RD_1LE0RC_0LG1LF_1LA1LA_---1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LA_0RE0LA_1RF1RG_---1RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RA_0LE0RA_1LF1LG_---1LD_1RB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_15 : ~halts (TM_from_str "1RB0RC_0LB1LC_0LD1RD_0RE0LF_1RF1LC_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_0RD1LD_0LE0RF_1LF1RC_1RD1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_16 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0RG_1RF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0LG_1LF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_17 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LE0LD_1LC1RG_0RF0LD_1LE1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_0RE0RD_1RC1LG_0LF0RD_1RE1LD_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_18 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF0RB_1LE0LA_1RD0LD_1RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LF0LB_1RE0RA_1LD0RD_1LG---_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA0LD_0RB1LE_0RF0LF_0LG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA0RD_0LB1RE_0LF0RF_0RG0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_20 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LB_1LA0LB_0RF0RA_1RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RB_1RA0RB_0LF0LA_1LD0LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6518_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LB_1LA0LB_0RF0RA_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RB_1RA0RB_0LF0LA_1LD1LG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_22 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LA0LE_1LF0LG_1RE0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LF_1RA0RE_1RF0RG_1LE0RE_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_23 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0LB_1RF0RE_1LB1LF_0LE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1RD0RB_1LF0LE_1RB1RF_0RE0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6518_24 : ~halts (TM_from_str "1RB0RD_1RC0RE_0RD0RG_1LE0LA_0LF---_0RB0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_0LD0LG_1RE0RA_0RF---_0LB0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
