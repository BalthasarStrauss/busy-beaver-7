(* CTL7D_5207.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5207) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_00 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LE1LD_1LA0LC_0RF0RB_0LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RE1RD_1RA0RC_0LF0LB_0RA1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RF_1RA1LE_0LA1LE_1RE1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD0LF_1LA1RE_0RA1RE_1LE1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_02 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LA_1RE0RC_1LE1RB_1LG---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RA_1LE0LC_1RE1LB_1RG---_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_03 : ~halts (TM_from_str "1RB1LG_1RC1LD_1RD0RA_1LE1RC_---1RF_1LB0LA_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1LD0LA_1RE1LC_---1LF_1RB0RA_0RF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5207_04 : ~halts (TM_from_str "1RB1RA_0LC0RG_0LE1LD_1LC0LC_1RF0RE_1LA---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_0RE1RD_1RC0RC_1LF0LE_1RA---_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5207_05 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LE1RD_1LC0RB_0LF1LB_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1RE1LD_1RC0LB_0RF1RB_1LG0LD_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_06 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0LA_---1RF_1RG0RA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0RA_---1LF_1LG0LA_0LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5207_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE0RF_0RA0LF_0LE0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE0LF_0LA0RF_0RE0RG_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0RA0LE_0LF0LA_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0LA0RE_0RF0RA_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_09 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD0LB_1RE1RC_1LF0RG_0RD0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD0RB_1LE1LC_1RF0LG_0LD0RA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_10 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RD_1RF0LE_1LB0LD_0RA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD1LD_1LF0RE_1RB0RD_0LA---_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5207_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_0LE1LC_1RA0LE_---1RG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_0RE1RC_1LA0RE_---1LG_0LB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_12 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RF1LD_1LE---_1LA0LB_0RA0LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RF_0LF1RD_1RE---_1RA0RB_0LA0RG_1LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_13 : ~halts (TM_from_str "1RB1RC_0LA---_0RD1RA_1LE0RG_1LF1LF_1RA1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_0LD1LA_1RE0LG_1RF1RF_1LA1RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_14 : ~halts (TM_from_str "1RB1RC_0LA0LC_1RD1LE_1RE0RF_1LC1LA_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RC_1LD1RE_1LE0LF_1RC1RA_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5207_15 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD0RA_1LA0LE_0LB---_0LG0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD0LA_1RA0RE_0RB---_0RG0RG_0RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5207_16 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RF1LD_0RA0LE_1LD1LC_---0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1LF1RD_0LA0RE_1RD1RC_---0LG_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_17 : ~halts (TM_from_str "1RB1RC_1LB0RA_0LD1RA_1LE0RD_0LF---_1LG0LD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_0RD1LA_1RE0LD_0RF---_1RG0RD_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_18 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RD_0RG0LE_1LF0LA_0LA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LD_0LG0RE_1RF0RA_0RA0RF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_19 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RG_---0LE_1LF1LC_0LA0LF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LG_---0RE_1RF1RC_0RA0RF_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_20 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0LD_0LE0RE_1RA1RF_1LG0LF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LD0RD_0RE0LE_1LA1LF_1RG0RF_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_21 : ~halts (TM_from_str "1RB1RC_1RC0RE_1RD0RA_0LE0LD_1RF1LE_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1LD0LA_0RE0RD_1LF1RE_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5207_22 : ~halts (TM_from_str "1RB1RD_0LC0RC_0LF1LD_0RE1RG_---1LB_1RF1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_0RF1RD_0LE1LG_---1RB_1LF1RA_1RC0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_23 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LA_1LE0LD_1LF1LC_0RC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RA_1RE0RD_1RF1RC_0LC0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5207_24 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LF_1LE0LD_1RE1LC_1RB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RF_1RE0RD_1LE1RC_1LB0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
