(* CTL7D_1393.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1393) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1393_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_1RA0LE_1RB1LF_1RA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LE0RD_1LA0RE_1LB1RF_1LA1RE_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1RB1LC_0RB1RD_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1LB1RC_0LB1LD_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RA1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LB_1RE---_1LF1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RB_1LE---_1RF1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0RC1RG_1LA---_0RB1LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0LC1LG_1RA---_0LB1RA_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_05 : ~halts (TM_from_str "1RB0LG_1LC1LA_---0LD_1RE1LD_0RF1RE_1LG1RF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_---0RD_1LE1RD_0LF1LE_1RG1LF_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LB_1RF1RE_0RD0RG_1LC---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RB_1LF1LE_0LD0LG_1RC---_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_07 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0LD_0LE1RF_1LA1LE_0RD1RG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0RD_0RE1LF_1RA1RE_0LD1LG_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_08 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_1RB0RC_1RF1LD_1RA---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_1LB0LC_1LF1RD_1LA---_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_09 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LE1RD_0RB1RC_1LF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_0RE1LD_0LB1LC_1RF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RA_1LA1RE_0RF---_1RD0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LA_1RA1LE_0LF---_1LD0LG_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LE0LD_1RF0LF_0RB1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RE0RD_1LF0RF_0LB1RF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_1RE0RD_1LF1RD_0LB0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_1LE0LD_1RF1LD_0RB0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1LB0LE_0RF1LF_1RA---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_1RB0RE_0LF1RF_1LA---_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1393_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RF_0RE0RG_1LF---_1LC1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0LF_0LE0LG_1RF---_1RC1LA_1RA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD1LF_0RF0LE_---1RF_1LA1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD1RF_0LF0RE_---1LF_1RA1LD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_16 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_1LD0RE_1LF1RB_1LA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD---_1RD0LE_1RF1LB_1RA---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE0LD_1LE0RF_1RA1RD_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE0RD_1RE0LF_1LA1LD_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_18 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1LE0RF_1RD---_1LF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1RE0LF_1LD---_1RF1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_19 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_1RD---_1RC1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_1LD---_1LC1RC_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_20 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LD0LC_1RE0RG_1RA1RF_1LF1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_1RD0RC_1LE0LG_1LA1LF_1RF1RB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_21 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LG0LD_1LE0RF_1RF0LE_0RC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LD_1RG0RD_1RE0LF_1LF0RE_0LC1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_22 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1LG_0RE1RC_---0RF_1LG1RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD1RG_0LE1LC_---0LF_1RG1LA_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_23 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LC0RD_1RA0LE_1RF0LD_1LE1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RC0LD_1LA0RE_1LF0RD_1RE1LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1393_24 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_1LE1RG_0LF0LE_1RF0LA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD---_1RE1LG_0RF0RE_1LF0RA_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
