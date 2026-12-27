(* CTL7D_3634.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3634) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_00 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1RD1LE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1LD1RE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3634_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_0LD1RF_1LE1LA_0LA0LD_1RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_0RD1LF_1RE1RA_0RA0RD_1LG0RG_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_02 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RE0LA_1LA0LD_0LF1RB_1RG0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1LE0RA_1RA0RD_0RF1LB_1LG0LF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_03 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE---_1RC0RF_1RG1RD_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE---_1LC0LF_1LG1LD_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3634_04 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LF1RA_1LB0RE_---0RF_1RC0LB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1RF1LA_1RB0LE_---0LF_1LC0RB_0RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_05 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD1LC_1RB0LE_1LC1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD1RC_1LB0RE_1RC1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_06 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF1LD_1RD1RE_0LE0RB_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RF1RD_1LD1LE_0RE0LB_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_07 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_1RE1LA_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_1LE1RA_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_---1LD_0LE1LG_0RF0LE_1LA1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---1RD_0RE1RG_0LF0RE_1RA1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_09 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_10 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LA0LB_1LB0RE_1RD1RF_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_1RA0RB_1RB0LE_1LD1LF_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_11 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LF0RA_0LE0LG_1LA1LB_---1RE_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1RF0LA_0RE0RG_1RA1RB_---1LE_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_12 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE1LD_0LC1LA_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LE1RD_0RC1RA_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1RD_1LA0LA_0RC1LF_0RG1RF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1LD_1RA0RA_0LC1RF_0LG1LF_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RF1LD_1LA0LA_0RB0RF_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LF1RD_1RA0RA_0LB0LF_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_15 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RC1LD_1LA0LC_0RA1RF_0RG1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LC1RD_1RA0RC_0LA1LF_0LG1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_16 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0RA_0LE0LG_1LA1LB_0RA0LB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_---0LA_0RE0RG_1RA1RB_0LA0RB_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_17 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1RA_---0LE_1RF0LF_0RB1LD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1LA_---0RE_1LF0RF_0LB1RD_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_18 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_0RG0LE_1LF0LB_0LC0RC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_0LG0RE_1RF0RB_0RC0LC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_19 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LD_1RE1RF_1LA1RG_1LC0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RD_1LE1LF_1RA1LG_1RC0RF_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_20 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RF_0LA1LE_1LB1LG_0RD1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LF_0RA1RE_1RB1RG_0LD1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_21 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1LG_1LC0LD_1RE0RF_0RB1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1RG_1RC0RD_1LE0LF_0LB1RA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_22 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0RB_0LE1LF_0LA1LE_1RC---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0LB_0RE1RF_0RA1RE_1LC---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3634_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA---_0LE0LB_1RF0RA_0RE0LB_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA---_0RE0RB_1LF0LA_0LE0RB_0RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3634_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RD_1RG1LE_1RF1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LD_1LG1RE_1LF1RF_0RA0RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
