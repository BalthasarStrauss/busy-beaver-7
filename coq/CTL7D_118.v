(* CTL7D_118.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 118) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0RF0LE_0RB0LD_0LC1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LB_0LF0RE_0LB0RD_0RC1RA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD---_1RE0RA_1LF0LF_0LB1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD---_1LE0LA_1RF0RF_0RB1RE_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_02 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD1RA_1LA1LF_0LF1RB_1LD0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD1LA_1RA1RF_0RF1LB_1RD0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_03 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD---_1LE1LD_1RF0LC_0RD1LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD---_1RE1RD_1LF0RC_0LD1RA_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1RE_0LE1LD_1RA1LF_1RA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD1LE_0RE1RD_1LA1RF_1LA0RF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_05 : ~halts (TM_from_str "1RB0RG_1RC1LB_0RD1RD_1LE0RC_0LE1LF_0LA0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_0LD1LD_1RE0LC_0RE1RF_0RA0LA_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_06 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LC_0RE0RA_1LF---_1RG0LB_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RC_0LE0LA_1RF---_1LG0RB_0RG1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_07 : ~halts (TM_from_str "1RB0RG_1RC1LC_1RD1LE_1LB0RA_1LG0LF_1LG---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1LD1RE_1RB0LA_1RG0RF_1RG---_1RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_08 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB---_1LE1LD_1RF0LB_1RA1RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0RB---_1RE1RD_1LF0RB_1LA1LA_0LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_09 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB1RE_1LB1LC_---0RF_0RA0LG_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0RB1LE_1RB1RC_---0LF_0LA0RG_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD---_1LE1LD_1RF0LB_1RA1RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0RD---_1RE1RD_1LF0RB_1LA1LA_0LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RC_1LE0LB_1RF0RG_---1RA_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB1LC_1RE0RB_1LF0LG_---1LA_0LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_12 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD1RA_0RA0LE_1LF0LB_1RF0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RD1LA_0LA0RE_1RF0RB_1LF0LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LE_1RF0LC_0LB0RA_1RD1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0RE_1LF0RC_0RB0LA_1LD1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_14 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_0RB0LC_1LF0RA_0LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_0LB0RC_1RF0LA_0RC0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_15 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RC_1RB0LE_0LC0LF_1RC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LC_1LB0RE_0RC0RF_1LC1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_16 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RF_0LE0LD_1LB1RG_1RC---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LF_0RE0RD_1RB1LG_1LC---_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_17 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LG_0RF0LE_1LC0LC_---1RA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RG_0LF0RE_1RC0RC_---1LA_1RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_18 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD1LD_1RE1LC_0RA1RF_---1RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RD1RD_1LE1RC_0LA1LF_---1LA_1RD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_19 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD1LD_1RE1LC_0RA1RF_---1RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RD1RD_1LE1RC_0LA1LF_---1LA_1RD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_20 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_1LF0LE_0LC0RA_0RB0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_1RF0RE_0RC0LA_0LB0LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_21 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RA_0RG0LE_1LD1LF_0LD---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD0LA_0LG0RE_1RD1RF_0RD---_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_118_22 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RE_1LC0LE_0RA0LF_0LE1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1LD1LE_1RC0RE_0LA0RF_0RE1RE_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_23 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_1LF1LE_---1LB_0RA0LE_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_1RF1RE_---1RB_0LA0RE_1LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_118_24 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_1LF1LE_1RF1LB_0RA0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_1RF1RE_1LF1RB_0LA0RE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
