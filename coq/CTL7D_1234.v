(* CTL7D_1234.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1234) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_00 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RD0LB_0RE0RC_0LA0RG_---0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1LD0RB_0LE0LC_0RA0LG_---0RG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_01 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RD0RD_0RG1RE_1LB1RC_0LA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1LD0LD_0LG1LE_1RB1LC_0RA0RB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_02 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE1RD_1LB0RC_1LA1LG_1LB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE1LD_1RB0LC_1RA1RG_1RB0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_0LA1LD_0RE0LC_---1RA_1RG1RF_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0RA1RD_0LE0RC_---1LA_1LG1LF_0RE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0LB_1RE---_0RB1RF_0RF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0RB_1LE---_0LB1LF_0LF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_05 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0LC_1RE1RA_1LC1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0RC_1LE1LA_1RC1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_06 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LE0LD_1LB1LG_0RF0RA_1RE0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RE0RD_1RB1RG_0LF0LA_1LE0RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_07 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_0RA1RE_1LC1RF_0RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_0LA1LE_1RC1LF_0LG1LD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_08 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0RD1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0LD1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_09 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0RD1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0LD1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1234_10 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD1LA_0RE1RD_0LA0RE_0LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD1RA_0LE1LD_0RA0LE_0RG0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_11 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RF0RD_1RC0LE_1LB1RG_0RE0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LF0LD_1LC0RE_1RB1LG_0LE0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_12 : ~halts (TM_from_str "1RB1LF_1LC1LC_1LA0RD_1RC0LE_1LD0RG_1RE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RC_1RA0LD_1LC0RE_1RD0LG_1LE---_0RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_13 : ~halts (TM_from_str "1RB1LF_1LC1LD_---1LA_1RG0RE_1LF1RD_0LA0LG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_---1RA_1LG0LE_1RF1LD_0RA0RG_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_14 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RD0LB_1RG1RE_0RA0RF_1LB1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_0LD0RB_1LG1LE_0LA0LF_1RB1LD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_15 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RD0LB_1RG1RE_0RA0RF_1LB1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LD0RB_1LG1LE_0LA0LF_1RB1LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_16 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RD1LA_1RE0LC_0RA0LF_0LG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LD1RA_1LE0RC_0LA0RF_0RG0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_17 : ~halts (TM_from_str "1RB1LF_1LC1LE_---1RD_1RA1LB_1RF0LG_1LE0RC_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_---1LD_1LA1RB_1LF0RG_1RE0LC_1RD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_18 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RA0LA_---0RF_0LG0RC_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LA0RA_---0LF_0RG0LC_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_19 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RA0LA_0RG0RF_0RE0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LA0RA_0LG0LF_0LE0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_20 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LA0RD_1RC0LE_1LD0RG_1RE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1RA0LD_1LC0RE_1RD0LG_1LE---_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_21 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RD1LB_---0LE_0LB0RF_1RG0RD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1LD1RB_---0RE_0RB0LF_1LG0LD_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1234_22 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RE0RD_0RF0RB_1LA1RC_0RB1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1LE0LD_0LF0LB_1RA1LC_0LB1LG_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_23 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0RD_1LE1RD_1RC1LA_0LG0LE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_---0LD_1RE1LD_1LC1RA_0RG0RE_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1234_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0RD_1RE1LD_1LA0RD_1LB0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_---0LD_1LE1RD_1RA0LD_1RB0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
