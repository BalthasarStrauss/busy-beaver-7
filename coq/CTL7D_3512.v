(* CTL7D_3512.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3512) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_00 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_1LD0LF_0LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_1RD0RF_0RG0RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_01 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA0LG_1LB0LB_1RC0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA0RG_1RB0RB_1LC0LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_02 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1LA0RE_1RC---_1LC0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1LD0RF_1RA0LE_1LC---_1RC0LA_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_03 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_04 : ~halts (TM_from_str "1RB1LC_0LA1RC_1RD0LF_1LA1RE_1RC0RG_1LA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_1LD0RF_1RA1LE_1LC0LG_1RA0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB1RE_1LC0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB1LE_1RC0LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_06 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0LG_1LE0RF_1LA1LE_0RD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_0RD0RG_1RE0LF_1RA1RE_0LD1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_07 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LD_1RE0RC_1LF1RD_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD0RD_1LE0LC_1RF1LD_1RA0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_08 : ~halts (TM_from_str "1RB1LC_0LC0LD_1RF1LD_1RE0LB_0RA1LA_0RB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_1LF1RD_1LE0RB_0LA1RA_0LB0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3512_09 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LC_0LA1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RC_0RA1LF_0LG0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_10 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LF1RD_1RE1LA_1RC---_1LG0LF_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RF1LD_1LE1RA_1LC---_1RG0RF_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_11 : ~halts (TM_from_str "1RB1LC_0LC1LA_1RD1LC_0RG1LE_---0LF_0RB0LD_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_1LD1RC_0LG1RE_---0RF_0LB0RD_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_12 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LG_0LA0RF_0RA1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LE0RD_1RA0RG_0RA0LF_0LA1RC_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_13 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LG_0LF0RF_0RA1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LE0RD_1RA0RG_0RF0LF_0LA1RC_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3512_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_1RE0LE_1LF0RA_0LA1LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_1LE0RE_1RF0LA_0RA1RE_0RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_15 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LF_0LE1RA_0LG1RC_0LD0RB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RF_0RE1LA_0RG1LC_0RD0LB_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_16 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LA_0RG1RE_1LA1RF_1LA1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RA0RA_0LG1LE_1RA1LF_1RA1LD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_17 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD0LE_0LE1RC_1LA1LD_0RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD0RE_0RE1LC_1RA1RD_0LG---_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_18 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_0RG1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_0LG1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_19 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_1LE1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_1RE1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_20 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD---_1LF0RE_0LG1RD_1RB0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD---_1RF0LE_0RG1LD_1LB0RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_21 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LE_1RA1LD_0LF0LA_0RG---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RE_1LA1RD_0RF0RA_0LG---_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3512_22 : ~halts (TM_from_str "1RB1LC_1LA1LB_1RD1LF_1RA1RE_0RG0RC_1RD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RB_1LD1RF_1LA1LE_0LG0LC_1LD0RA_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3512_23 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LA_1LA1RE_0RG0RF_1LD1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RA_1RA1LE_0LG0LF_1RD1LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3512_24 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RE_1RF0RB_0RG0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LE_1LF0LB_0LG0LD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
