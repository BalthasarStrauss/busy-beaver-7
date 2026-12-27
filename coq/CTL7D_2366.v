(* CTL7D_2366.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2366) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_00 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE0RD_0RC1RD_1LA1LE_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE0LD_0LC1LD_1RA1RE_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_01 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD---_1RE1LB_1LA0LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD---_1LE1RB_1RA0RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LC_0LE---_1LA1RE_0LC1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD0RC_0RE---_1RA1LE_0RC1RG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_03 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1LA_1RE0RD_1LE0LC_0LG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_1LD1RA_1LE0LD_1RE0RC_0RG---_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_04 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD1RG_1LE0LE_0LF0LD_1RF0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD1LG_1RE0RE_0RF0RD_1LF0RC_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2366_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RF0RD_---1RE_0LA1RG_0LG1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_0LF0LD_---1LE_0RA1LG_0RG1RG_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2366_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LA_---1RE_0RB0RA_1RD0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RA_---1LE_0LB0LA_1LD0RG_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2366_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF1LA_---0RE_1RA0RG_0LE0LF_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LF1RA_---0LE_1LA0LG_0RE0RF_1RG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_08 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_0LE0LD_1RE0RB_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_0RE0RD_1LE0LB_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2366_09 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RG1RD_1LE0RE_0LF0RA_1LA0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1LG1LD_1RE0LE_0RF0LA_1RA0RD_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_11 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE1RD_1RA0RC_1LA1LD_1LE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LE1LD_1LA0LC_1RA1RD_1RE0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD---_1RE0RG_1LA0RF_1RD0LB_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD---_1LE0LG_1RA0LF_1LD0RB_0LF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_13 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LD_1RE0LC_1LA0RA_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0RD_1LE0RC_1RA0LA_1RB1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LA_0RE0RC_1LF0RG_1LA1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD0RA_0LE0LC_1RF0LG_1RA1RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_15 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_16 : ~halts (TM_from_str "1RB1LG_0LC1LA_---1LD_1LE1LF_1RF0LD_1LB0RE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_---1RD_1RE1RF_1LF0RD_1RB0LE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_17 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_0RE1RG_1LD1LF_1LD0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_0LE1LG_1RD1RF_1RD0RG_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2366_18 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1LF_1RE0RF_1LC0RD_1RA0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1RF_1LE0LF_1RC0LD_1LA0RG_1LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_19 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_20 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_21 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_0LF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_22 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_23 : ~halts (TM_from_str "1RB1LG_1LC---_---0LD_1RE0LE_1RF1LC_1LA0LG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_---0RD_1LE0RE_1LF1RC_1RA0RG_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2366_24 : ~halts (TM_from_str "1RB1LG_1LC---_0LD0LC_1RE1RA_0RF1LD_1RD0RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0RD0RC_1LE1LA_0LF1RD_1LD0LA_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
