(* CTL7D_246.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 246) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_08 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_09 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_13 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_15 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_17 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_18 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_19 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
