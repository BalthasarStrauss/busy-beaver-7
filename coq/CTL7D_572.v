(* CTL7D_572.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 572) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_00 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RB0LD_1LB---_1LD0RF_0LB1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LB0RD_1RB---_1RD0LF_0RB1LG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_01 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LB_1RA1RC_---1LF_1LG0LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RB_1LA1LC_---1RF_1RG0RE_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_02 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LC_1RE0RF_1LF1RA_0RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RC_1LE0LF_1RF1LA_0LG0RF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_03 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LC_1RE0RF_1LF1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RC_1LE0LF_1RF1LA_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_04 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF0LD_1LA---_0LG1RA_0LB0RA_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF0RD_1RA---_0RG1LA_0RB0LA_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_05 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF0RD_0LE1RE_0LB1RG_1LB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF0LD_0RE1LE_0RB1LG_1RB1LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_06 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE0RA_1RA0LE_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE0LA_1LA0RE_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_07 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE1LD_1RA1RB_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE1RD_1LA1LB_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE1RB_1RA---_0LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE1LB_1LA---_0RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_09 : ~halts (TM_from_str "1RB0RC_1LC1LF_1LD0LB_0RE0LB_1RD1RA_1LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1RD0RB_0LE0RB_1LD1LA_1RG0RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_572_10 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_0LE1LF_1LC0RD_1LG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_0RE1RF_1RC0LD_1RG1LA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_572_11 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_0LE1LF_1RD1LC_1LG0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_0RE1RF_1LD1RC_1RG0LE_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_12 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1LE0LG_1RB0LB_1LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_1RE0RG_1LB0RB_1RB0RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_13 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1LE1LC_0LF0LG_1LB0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_1RE1RC_0RF0RG_1RB0RF_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1LE1LC_1RB0LG_1LB0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_1RE1RC_1LB0RG_1RB0RF_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_15 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LD0LC_0RE0LB_0RF---_1LB1RD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0RD0RC_0LE0RB_0LF---_1RB1LD_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_16 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RD0LB_1RF0LE_0LD---_1LG1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0LD0RB_1LF0RE_0RD---_1RG1LA_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_17 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LA1RD_0RC1LE_---0LF_1RG0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RA1LD_0LC1RE_---0RF_1LG0RD_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_572_18 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LD0LB_1RE0LC_---0RF_1RA0RC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RD0RB_1LE0RC_---0LF_1LA0LC_1RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_572_19 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LD0LB_1RE0LC_---0RF_1RA0RC_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RD0RB_1LE0RC_---0LF_1LA0LC_1RE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_20 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LF1LD_0LE0RA_0RE0LB_1RD1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RF1RD_0RE0LA_0LE0RB_1LD1RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_21 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LF1LD_0LE0RA_0RE0LB_1RD1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RF1RD_0RE0LA_0LE0RB_1LD1RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_22 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_23 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RA0LD_0LE0LF_1RE0RB_1RC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LA0RD_0RE0RF_1LE0LB_1LC0RC_---0RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_572_24 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RA1RD_---1RE_0RF1RC_1LF0LB_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LA1LD_---1LE_0LF1LC_1RF0RB_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
