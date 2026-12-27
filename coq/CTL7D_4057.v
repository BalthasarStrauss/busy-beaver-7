(* CTL7D_4057.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4057) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_00 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LD0LA_0RC1LE_1RG1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0RD0RA_0LC1RE_1LG1RF_1RB1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_01 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RG_1LF1LE_0RD0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LG_1RF1RE_0LD0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_1RE0LD_1LB1LF_1LG1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD0LA_1LE0RD_1RB1RF_1RG1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_03 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1LA_1RF0LE_1LB1LE_1RB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD1RA_1LF0RE_1RB1RE_1LB1LG_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_04 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1LG_0RB1LD_1LA0RF_0RA0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1RG_0LB1RD_1RA0LF_0LA0RA_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_05 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0LA_1RE0RA_0LF---_1LG1LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0RA_1LE0LA_0RF---_1RG1RF_1RB0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_06 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD1RA_1LE---_0RG1LF_0LG0LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD1LA_1RE---_0LG1RF_0RG0RA_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE1LD_0LC0LA_1RF1RB_---1LB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1LE1RD_0RC0RA_1LF1LB_---1RB_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_08 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_1LE0LB_1RA0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_1RE0RB_1LA0RF_1RD1RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_09 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_1RB1LE_1LF0LD_0RA1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_1LB1RE_1RF0RD_0LA1RG_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4057_10 : ~halts (TM_from_str "1RB1RC_0LA0RB_1RD---_1LE1RF_1RD0LF_0RA0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LB_1LD---_1RE1LF_1LD0RF_0LA0RG_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_11 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD1RG_1LE0LC_0LF0LE_1RF1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1LD1LG_1RE0RC_0RF0RE_1LF1RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4057_12 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD0LA_1LB0RC_1LG1LF_1LB0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RE_1LD0RA_1RB0LC_1RG1RF_1RB0RB_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_13 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD0LE_1RE0LA_1LF0RC_1LB1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_0LD0RE_1LE0RA_1RF0LC_1RB1RE_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_14 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0LE_0LB1LE_0RF0LD_0RC1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0RE_0RB1RE_0LF0RD_0LC1LF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_15 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1RG0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1LG0RE_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_16 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_1LF0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_1RF0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_17 : ~halts (TM_from_str "1RB1RC_0LC0RD_0LD1LC_1RE0LE_1RF1LG_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_0RD1RC_1LE0RE_1LF1RG_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_18 : ~halts (TM_from_str "1RB1RC_0LC1RF_0RA0LD_1LE1LC_0LC1LG_1RG---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LF_0LA0RD_1RE1RC_0RC1RG_1LG---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_19 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD1RE_1LD0LA_1RF0RG_1RB0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_0RD1LE_1RD0RA_1LF0LG_1LB0LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_20 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RD_0LE0LE_1RF0LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD0LD_0RE0RE_1LF0RF_1LA0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_21 : ~halts (TM_from_str "1RB1RC_1LA0LD_1LD1RC_---1LE_1LF1LB_1RG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_1RD1LC_---1RE_1RF1RB_1LG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_22 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RC0LC_0RA1RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LC0RC_0LA1LG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_23 : ~halts (TM_from_str "1RB1RC_1LC---_0RG0LD_1LE0LA_0LF0RF_1LC0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LG0RD_1RE0RA_0RF0LF_1RC0RG_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4057_24 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0RD_1LE1LD_1RA0LG_0RE0LC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF0LD_1RE1RD_1LA0RG_0LE0RC_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
