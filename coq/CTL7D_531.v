(* CTL7D_531.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 531) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1RD_1LB0LC_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1LD_1RB0RC_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LF0LD_1LA1LC_1RA1RB_1LG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RF0RD_1RA1RC_1LA1LB_1RG0LF_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_531_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LG0LD_1RA1LF_0RF1RD_0LA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RG0RD_1LA1RF_0LF1LD_0RA0LC_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LD_1RA0LA_1RD0RF_1RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RD_1LA0RA_1LD0LF_1LG1LD_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LA1LC_1RA1RB_0LG1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1RA1RC_1LA1LB_0RG1RD_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LA1LC_1RA1RB_1LG1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1RA1RC_1LA1LB_1RG1RD_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LA1LC_1RA1RB_1LG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1RA1RC_1LA1LB_1RG1RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_07 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1LE0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1RE0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1RE0LG_0RB1LC_---0LA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1LE0RG_0LB1RC_---0RA_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RE0LD_1LC1LD_0LE1RF_0RG0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LE0RD_1RC1RD_0RE1LF_0LG0RG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RE0LD_1LC1LD_0RG1RF_0LB1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LE0RD_1RC1RD_0LG1LF_0RB1LB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RF1LD_1LE0LG_1RA0LC_0RA1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LF1RD_1RE0RG_1LA0RC_0LA1RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_0RE1RE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_0LE1LE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LE_0RB0LG_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RE_0LB0RG_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0LB---_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0RB---_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RE1LF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LE1RF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_16 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_1RE1LA_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_1LE1RA_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_17 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA1LD_0LE0LG_1RE1LF_1LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA1RD_0RE0RG_1LE1RF_1RB1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA1LD_1RE1LF_1LF1RE_1LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA1RD_1LE1RF_1RF1LE_1RG0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1LE0LB_0LA1LG_1RB0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD0LA_1RE0RB_0RA1RG_1LB0RF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RD_1RA1LE_0LC0LG_0LC0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD0LD_1LA1RE_0RC0RG_0RC0RB_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_21 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LC_0RE0LG_1RB1LD_1RA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD1RC_0LE0RG_1LB1RD_1LA1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_22 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD1LC_1RE1LA_0RA0RG_0LG0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD1RC_1LE1RA_0LA0LG_0RG0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_531_23 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RD0LC_0LB1LE_1LA0RG_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0LD0RC_0RB1RE_1RA0LG_1LA1LE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_531_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RE1LD_1RE0LG_---1RB_1RA1RC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0LE1RD_1LE0RG_---1LB_1LA1LC_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
