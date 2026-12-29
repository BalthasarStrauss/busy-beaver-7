(* CTL7D_245.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 245) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1RD0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1LB0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1LC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1LD0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1RB_1LF1LG_1LF0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_06 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LE1RD_1LG0RC_1LF---_0RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RE1LD_1RG0LC_1RF---_0LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_07 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LE1RD_1LG0RC_1LF---_1RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RE1LD_1RG0LC_1RF---_1LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_08 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_10 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_11 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_245_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_245_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_15 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_16 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_17 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_18 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_19 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_20 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_21 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_22 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_23 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_24 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
