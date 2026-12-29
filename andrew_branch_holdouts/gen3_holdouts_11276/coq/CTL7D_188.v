(* CTL7D_188.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 188) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_00 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_04 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_07 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_10 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_14 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RD0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_15 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0RF0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_16 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD0RC_1RE1RB_1LF1LG_0LC0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_17 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RD0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_18 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LG0RC_1LF---_0RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RG0LC_1RF---_0LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_19 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LG0RC_1LF---_1RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RG0LC_1RF---_1LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_20 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_21 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_22 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_23 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RF0RD_0LG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_0LF0LD_0RG0LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
