(* CTL7D_2854.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2854) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2854_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF1LD_1RE0LA_0RB0RC_0RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RF1RD_1LE0RA_0LB0LC_0LD1RF_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LD_1RE0RA_0RC0RF_1LB1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RD_1LE0LA_0LC0LF_1RB1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1RD_1RB1RE_1LF0RC_1RD0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1LD_1LB1LE_1RF0LC_1LD0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LD1RD_1RE0RB_1LA1RG_0RD0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RD1LD_1LE0LB_1RA1LG_0LD0RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0LC_1RE0LD_1RB0RA_1RF1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RD0RC_1LE0RD_1LB0LA_1LF1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_---1LF_1RC0LA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_---1RF_1LC0RA_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_06 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD0LA_0RE0RG_0RF---_1RG1LF_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD0RA_0LE0LG_0LF---_1LG1RF_1RA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2854_07 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RF_1RE0LB_0RA1RE_1RG---_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LF_1LE0RB_0LA1LE_1LG---_1LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_08 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RG_0RA1LE_0RB0LB_0LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0LG_0LA1RE_0LB0RB_0RD---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_09 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD1LB_1RA1LE_1RE1LF_1LC0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1RD1RB_1LA1RE_1LE1RF_1RC0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RG_0RB0LE_1LB1RF_0LD---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LG_0LB0RE_1RB1LF_0RD---_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_1LE0LE_1LA0LB_1LD1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_1RE0RE_1RA0RB_1RD1RG_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_12 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB0RE_1LF1LC_---1RD_1LG1LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB0LE_1RF1RC_---1LD_1RG1RD_0RA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_13 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RC_1RA0RE_---1LC_1RD0LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LC_1LA0LE_---1RC_1LD0RG_1RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LC1RD_1RB0LE_---1LA_0LG1LE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RC1LD_1LB0RE_---1RA_0RG1RE_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RD_0RE1LC_1LA0LF_0RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0LD_0LE1RC_1RA0RF_0LD1RG_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_16 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LF_1LE1LD_0RA0LC_1RF0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RF_1RE1RD_0LA0RC_1LF0RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_17 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0LE_1RE1RD_1LF0RG_1RE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1LD0RE_1LE1LD_1RF0LG_1LE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD0RG_1LA1LD_1RA0LF_0LA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0RD0LG_1RA1RD_1LA0RF_0RA1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_19 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD0RE_0LA1LD_1LA1RE_1RG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0RD0LE_0RA1RD_1RA1LE_1LG0LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_20 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_1LA0RE_1LD1RB_0RC0LA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_1RA0LE_1RD1LB_0LC0RA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2854_21 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RB_0RE0RG_1LF---_0LB1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LB_0LE0LG_1RF---_0RB1RF_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_22 : ~halts (TM_from_str "1RB0LG_0LC---_0LD1LC_1RE1RD_0RF1LA_1LG0RC_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0RD1RC_1LE1LD_0LF1RA_1RG0LC_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_23 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_0RA0RE_0LF1RD_1RD---_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_0LA0LE_0RF1LD_1LD---_1RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2854_24 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LF0RD_1RE---_1RC1RG_1RG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_1RF0LD_1LE---_1LC1LG_1LG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
