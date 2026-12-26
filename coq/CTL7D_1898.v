(* CTL7D_1898.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1898) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_1LF1LE_1RF0LC_0RA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LD0RB_1RF1RE_1LF0RC_0LA0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_1RE1LF_---1LF_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_1LE1RF_---1RF_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1RE0LD_0RA---_0RG1LD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0LB_1LE0RD_0LA---_0LG1RD_1LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_1LE---_0RE1RF_0RA1RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_1RE---_0LE1LF_0LA1LG_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RC0LD_1LE0LA_1RE0RA_1LD0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LC0RD_1RE0RA_1LE0LA_1RD0LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_---0RD_1RF1LE_1LD1LG_1LE0RA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_---0LD_1LF1RE_1RD1RG_1RE0LA_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_0RE1LB_1RA0RB_1RG0LF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_0LE1RB_1LA0LB_1LG0RF_0LE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_08 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_09 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LE1LD_0LC0RA_1RF1LC_1RG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RE1RD_0RC0LA_1LF1RC_1LG0LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1898_10 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE0LD_1LC0LB_0RG0LA_0RC---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LE0RD_1RC0RB_0LG0RA_0LC---_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1898_11 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RF0LD_0LE0LA_1LC0RF_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LF0RD_0RE0RA_1RC0LF_0LA0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_12 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RG0LD_1LE0LG_1RA1RC_1RE---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LG0RD_1RE0RG_1LA1LC_1LE---_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_13 : ~halts (TM_from_str "1RB1RF_1LC1RC_---1LD_0LE0LG_1RE0LA_1LA0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_---1RD_0RE0RG_1LE0RA_1RA0LA_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_14 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RA0LD_0LE1LB_1RC1LE_0RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_0LA0RD_0RE1RB_1LC1RE_0LC1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_15 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RA0LD_1LE1RC_1LA0LF_1LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_0LA0RD_1RE1LC_1RA0RF_1RG1RD_---1RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_16 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LD0LB_0RE0RA_---1LF_1LG1RD_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RD0RB_0LE0LA_---1RF_1RG1LD_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_17 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE0LD_0LB0RG_0RA1LD_---1RE_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RE0RD_0RB0LG_0LA1RD_---1LE_0RE1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_18 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE0LD_0RB0LG_0RF0RC_1LD0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RE0RD_0LB0RG_0LF0LC_1RD0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_19 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE0LD_0RB0LG_0RF1LE_1LD0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RE0RD_0LB0RG_0LF1RE_1RD0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_20 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE0LD_1RC0LG_0RF1LE_1LD0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RE0RD_1LC0RG_0LF1RE_1RD0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_21 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LG0LD_1RE0LD_0RA0RA_1RB1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RG0RD_1LE0RD_0LA0LA_1LB1RE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_22 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LG0LD_1RE0LD_0RA0RF_1RB1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1RG0RD_1LE0RD_0LA0LF_1LB1RE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_23 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RA0LD_0LE0LD_1LC1LE_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LA0RD_0RE0RD_1RC1RE_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1898_24 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RA0RD_0LD1LE_0LC0LB_0RG---_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LA0LD_0RD1RE_0RC0RB_0LG---_0RB1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
