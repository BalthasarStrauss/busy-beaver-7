(* CTL7D_044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 44) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_0LE0LE_1LA1RA_0RB1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LG_0RE0RE_1RA1LA_0LB1LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LD_1RE0RF_1LF0LA_0RB0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1LD1RD_1LE0LF_1RF0RA_0LB0RB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_02 : ~halts (TM_from_str "1RB0LD_0LB0RC_1RD1RC_1LE0RF_---1LA_0LC1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1LD1LC_1RE0LF_---1RA_0RC1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_03 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA1LF_1LE---_1LC1LE_0RA1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA1RF_1RE---_1RC1RE_0LA1LG_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_04 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA1LF_1LE---_1LC1LE_0RA1RG_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA1RF_1RE---_1RC1RE_0LA1LG_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_05 : ~halts (TM_from_str "1RB0LD_0LC---_1RA0RD_1RE0RF_1LF1LE_1RC0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LA0LD_1LE0LF_1RF1RE_1LC0RG_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_06 : ~halts (TM_from_str "1RB0LD_0LC0RA_1LA1LC_0LE0LD_1RF1LE_---0RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LA_1RA1RC_0RE0RD_1LF1RE_---0LG_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_07 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RD1LA_0LE0LG_1LA0RF_1RE1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_1LD1RA_0RE0RG_1RA0LF_1LE1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_044_08 : ~halts (TM_from_str "1RB0LD_0LC1LC_1LE0RD_1LB1RF_1LA1RC_---0RG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RC_1RE0LD_1RB1LF_1RA1LC_---0LG_0LE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_044_09 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RF1LD_1RB0LF_0RC0RA_1LA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LF1RD_1LB0RF_0LC0LA_1RA0LG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LD1LC_1LE1LC_1RF0LA_---0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0RD1RC_1RE1RC_1LF0RA_---0LG_0LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_11 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LD1LC_1RE0LD_0RF---_1RA1RF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0RD1RC_1LE0RD_0LF---_1LA1LF_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_12 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LA1RF_1RC0LE_1RA1LD_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_1RA1LF_1LC0RE_1LA1RD_1LG---_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_13 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0LA_0LE0RF_1LB1LE_0RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1LD0RA_0RE0LF_1RB1RE_0LG0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_14 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0RA_0RE0LB_0LF0RG_1LA1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD0LA_0LE0RB_0RF0LG_1RA1RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_15 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC0RD_1LA1LE_0LA0LA_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RC0LD_1RA1RE_0RA0RA_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_16 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC0RD_1LA1LE_0LA0RD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RC0LD_1RA1RE_0RA0LD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_17 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC0RD_1LA1LE_0LA1LA_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RC0LD_1RA1RE_0RA1RA_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_18 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LC0RD_1LA1LE_0LA1LB_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RC0LD_1RA1RE_0RA1RB_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_19 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LC1RA_0LB1LE_1LF---_1LG0LF_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RC1LA_0RB1RE_1RF---_1RG0RF_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_20 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD0RA_1LE0LB_1LG0LF_1LA---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1LD0LA_1RE0RB_1RG0RF_1RA---_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RB_1LE1RF_0LG0LF_0RE---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1LD1LB_1RE1LF_0RG0RF_0LE---_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LG_1LA0RC_0RF1RE_---0LA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1RG_1RA0LC_0LF1LE_---0RA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_044_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0RF_1RE1RG_1LE0LF_1RA1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0LF_1LE1LG_1RE0RF_1LA1RA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_044_24 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0LA_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0RA_1LA1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
