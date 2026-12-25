(* CTL7D_039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 39) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_00 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0RF_1LB0LG_1RF0LD_1RC---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RE_1LD0LF_1RB0RG_1LF0RD_1LC---_0LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LE_0RE1RF_0RF1LG_1LB1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0RE_0LE1LF_0LF1RG_1RB1LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_02 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1LC_1RA1LG_0RF1RE_1LB1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD1RC_1LA1RG_0LF1LE_1RB1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_03 : ~halts (TM_from_str "1RB0LC_0LA1RG_1LD0RF_1LE1LA_1RC0RA_1LC1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LG_1RD0LF_1RE1RA_1LC0LA_1RC1LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_04 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD0LA_0RE0RF_1LA1RC_0RG---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD0RA_0LE0LF_1RA1LC_0LG---_1LE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_05 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD0LA_0RE0RF_1LA1RC_0RG---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD0RA_0LE0LF_1RA1LC_0LG---_1LE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_06 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1LC_1RE1LD_---0RF_1RG0RB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1RC_1LE1RD_---0LF_1LG0LB_0LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_07 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1LC_1RE1LD_---0RF_1RG0RB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1RC_1LE1RD_---0LF_1LG0LB_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_08 : ~halts (TM_from_str "1RB0LC_0LC---_0RD1LC_1RA0LE_1LF1RF_0RG0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_0LD1RC_1LA0RE_1RF1LF_0LG0RG_1LD1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_09 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LG0RD_1LE1RF_1LA---_1RB0RC_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_0RG0LD_1RE1LF_1RA---_1LB0LC_1LB1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_10 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LE1RD_1LA0RC_0LD1LC_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RE1LD_1RA0LC_0RD1RC_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_11 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LE0RD_1LC1RF_1LF1LA_1RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RE0LD_1RC1LF_1RF1RA_1LC0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_12 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LE1LD_0LC1LD_1RF0LA_---0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RE1RD_0RC1RD_1LF0RA_---0LG_0LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_13 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RE_1LE1LF_1RG1RD_0RA0LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0RD1LE_1RE1RF_1LG1LD_0LA0RD_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_14 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RE_1LE1LG_1RF0LD_1RG0RE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0RD1LE_1RE1RG_1LF0RD_1LG0LE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_15 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LG_1RE1RA_0LF0RD_1LD1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RG_1LE1LA_0RF0LD_1RD1RF_1LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_16 : ~halts (TM_from_str "1RB0LC_0RC0LA_0LD0RF_0LE1LC_1RF1LB_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RA_0RD0LF_0RE1RC_1LF1RB_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_17 : ~halts (TM_from_str "1RB0LC_0RC0LA_1LD1RG_0LE---_1LF0LE_1RA1RB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RA_1RD1LG_0RE---_1RF0RE_1LA1LB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_18 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0LF_1RE0LG_1LB1RD_0RD1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0RF_1LE0RG_1RB1LD_0LD1RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_19 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB0LF_1LF0LA_0LB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD1LG_1RB0RF_1RF0RA_0RB0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_20 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1RE_0LA1LD_1RF1RA_1LF1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1LE_0RA1RD_1LF1LA_1RF1RG_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_21 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_0RE0LC_1LF1RE_---0LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LG_0LE0RC_1RF1LE_---0RG_0RA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_039_22 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LA1RD_0RF1RE_1LF1RC_---0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RC_1RA1LD_0LF1LE_1RF1LC_---0RG_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_039_23 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LA1RD_0RG1RE_1LF1RC_0LA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RC_1RA1LD_0LG1LE_1RF1LC_0RA0RB_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_039_24 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1RG_0RF0LE_1RD0LD_0LC0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_1RA1LG_0LF0RE_1LD0RD_0RC0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
