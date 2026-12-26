(* CTL7D_2144.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2144) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LC0RD_1RA0LE_1RF0LD_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RC0LD_1LA0RE_1LF0RD_1LG---_1RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2144_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LC_0RE0LB_1RF1RA_0RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD0RC_0LE0RB_1LF1LA_0LA0LE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2144_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD0LD_1LE0LE_0LF0LA_0RA0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD0RD_1RE0RE_0RF0RA_0LA0LB_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_1LC0LB_0RA0LF_0RB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0RD_1RC0RB_0LA0RF_0LB0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE1LD_0RE0RG_0RB1LA_1RD0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE1RD_0LE0LG_0LB1RA_1LD0LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LF1LD_1RC0RE_1RF0LB_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RF1RD_1LC0LE_1LF0RB_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RB0LD_1LE1RC_1LC0LE_0RD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LB0RD_1RE1LC_1RC0RE_0LD1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_0RB1RF_0RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_0LB1LF_0LA1LE_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_0RB1RF_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_0LB1LF_0LA1LE_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1RA1LF_0RA---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1LA1RF_0LA---_1LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1RA1RG_0RA---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1LA1LG_0LA---_1LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1RA1RG_0RA---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1LA1LG_0LA---_1LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2144_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_1LE0LE_0LF0LA_0RA0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_1RE0RE_0RF0RA_0LA0LB_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE1LD_0LC0LB_1RD0LD_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE1RD_0RC0RB_1LD0RD_0LG---_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF1LD_0LE0LG_1LC0LE_---1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF1RD_0RE0RG_1RC0RE_---1LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_15 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA1LD_0RE0LC_---1LB_1LA0RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RA1RD_0LE0RC_---1RB_1RA0LG_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2144_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_0LE1RG_1RF1LD_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_0RE1LG_1LF1RD_0LG---_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA1RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_23 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LB_1RE0LC_1RC0RD_0RA1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RB_1LE0RC_1LC0LD_0LA1RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2144_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
