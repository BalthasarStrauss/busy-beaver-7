(* CTL7D_869.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 869) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_00 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_01 : ~halts (TM_from_str "1RB1LA_1LC1LG_1RA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1LA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_02 : ~halts (TM_from_str "1RB1LA_1LC1LG_1RA1RD_0RB1LE_---0LF_1RD0LD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1LA1LD_0LB1RE_---0RF_1LD0RD_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_03 : ~halts (TM_from_str "1RB1LA_1LC1LG_1RD1LB_---0RE_1LA0RF_1RE1LC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1LD1RB_---0LE_1RA0LF_1LE1RC_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_04 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LE1RD_---0RB_1LG1LF_0LA0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_1RE1LD_---0LB_1RG1RF_0RA0RG_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_05 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LF0LD_1RE1LD_1LA0RB_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_1RF0RD_1LE1RD_1RA0LB_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_06 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RG1RD_1LF0RE_1LD0RA_0LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LC_0LG1LD_1RF0LE_1RD0LA_0RA0RD_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_869_07 : ~halts (TM_from_str "1RB1LA_1LC1RC_1LF0RD_---0RE_1RF1RE_0LA0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LC_1RF0LD_---0LE_1LF1LE_0RA0RG_1RC1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_---0LD_1LA0RE_0LF1RE_1LC0LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_---0RD_1RA0LE_0RF1LE_1RC0RG_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1RA_0LA1RE_0RB0RC_0LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_1RF1LA_0RA1LE_0LB0LC_0RG0RE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_0LF0RF_0LE1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_0RF0LF_0RE1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_0LF0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_0RF0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_0RF0LB_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_0LF0RB_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_0RF0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_0LF0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1LB0RF_0LA1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1RB0LF_0RA1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_15 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1LB0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1RB0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_16 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1LF0RF_0LA1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1RF0LF_0RA1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1RA0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1LA0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA0RD_---1LE_1RF0LG_0RC0RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA0LD_---1RE_1LF0RG_0LC0LB_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_19 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1LD_1RE1LG_---0RF_0LF1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1RD_1LE1RG_---0LF_0RF1LA_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_20 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1RD_---0RB_1RF0LG_0RC0RB_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1LD_---0LB_1LF0RG_0LC0LB_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LC_1RA0LD_0RF0RA_1RF0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1RC_1LA0RD_0LF0LA_1LF0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_869_22 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA1LD_0RB0LG_0RF1RF_1RD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LA1RD_0LB0RG_0LF1LF_1LD1LB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_869_23 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_0RB0RF_1RA0RG_0LB1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LD0RC_0LB0LF_1LA0LG_0RB1LC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_869_24 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE0LD_1RA0LF_0LA0RC_1LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LE0RD_1LA0RF_0RA0LC_1RG0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
