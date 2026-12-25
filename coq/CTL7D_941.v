(* CTL7D_941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_00 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LG1RD_0RE0LB_0RF0LA_1LF0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RE_1RG1LD_0LE0RB_0LF0RA_1RF0LC_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_01 : ~halts (TM_from_str "1RB1LC_0LC1LF_---0RD_0RE1RD_1LF0LB_1LG0LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RF_---0LD_0LE1LD_1RF0RB_1RG0RE_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_941_02 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RD1LD_0LE0LC_1RF1LA_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RF_1LD1RD_0RE0RC_1LF1RA_1LG1LF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_03 : ~halts (TM_from_str "1RB1LC_0LC1RA_1LD0RB_1LE0LF_1RA---_1LG0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1RD0LB_1RE0RF_1LA---_1RG0RG_1RB1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_941_04 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_0RA0RD_0RG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_0LA0LD_0LG0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_941_05 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_0RA0RD_0RG1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_0LA0LD_0LG1RF_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_941_06 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_0RA0RD_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_0LA0LD_1LG0RD_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_941_07 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_0RA0RD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_0LA0LD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_941_08 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_1LD0RD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_1RD0LD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_09 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LA0RD_1LE1RG_1LF---_1RB0LC_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0RA0LD_1RE1LG_1RF---_1LB0RC_1LB0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_941_10 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LF1LA_0RE0RG_1RA0LG_---1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0RF1RA_0LE0LG_1LA0RG_---1RG_0RE0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_11 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LF1LA_1RE1LF_0RC0RA_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0RF1RA_1LE1RF_0LC0LA_1LA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_12 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE1LA_1RA0LD_0LD0RF_0RG0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_1LE1RA_1LA0RD_0RD0LF_0LG0LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_13 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA0LD_0RE0LG_1RF0RE_0RB1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RA0RD_0LE0RG_1LF0LE_0LB1RF_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_14 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA0LD_0RB1LA_0RF1RG_1RD0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA0RD_0LB1RA_0LF1LG_1LD0LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_15 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA0LD_0RB1LA_0RF1RG_1RD0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA0RD_0LB1RA_0LF1LG_1LD0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_16 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA0LD_1LA1LA_0RF1RG_1RD0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA0RD_1RA1RA_0LF1LG_1LD0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_17 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RD1LB_1RB0RG_1RF0LA_0RA1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1LD1RB_1LB0LG_1LF0RA_0LA1LA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_18 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RG0LD_1RE1LE_1LF---_1RG0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_0LG0RD_1LE1RE_1RF---_1LG0RF_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_19 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LA0LD_1RE1LA_0LD---_0RG1RB_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1RA0RD_1LE1RA_0RD---_0LG1LB_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_941_20 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1RD_0RB0LD_0LF0RC_0RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LE1LD_0LB0RD_0RF0LC_0LA1LG_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_941_21 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1RD_0RB0LD_1LA1LF_0RA1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LE1LD_0LB0RD_1RA1RF_0LA1LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_22 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RG0LD_0LE1LA_1RA0LA_0RC---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LG0RD_0RE1RA_1LA0RA_0LC---_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_941_23 : ~halts (TM_from_str "1RB1LC_0LC1RG_---1LD_1RE0LE_1LA0LF_1RE1RA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_---1RD_1LE0RE_1RA0RF_1LE1LA_0LF0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_941_24 : ~halts (TM_from_str "1RB1LC_0LC1RG_0LF0RD_0RE1LG_1RF---_0LA0RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_0RF0LD_0LE1RG_1LF---_0RA0LG_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
