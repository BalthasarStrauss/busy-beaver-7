(* CTL7D_089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 89) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_00 : ~halts (TM_from_str "1RB0RC_0LC1RD_1LG1LD_1RE1LC_---0RF_0RG1RF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LD_1RG1RD_1LE1RC_---0LF_0LG1LF_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_01 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LE0RD_1LC1LG_0RF0LD_---1RA_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1RE0LD_1RC1RG_0LF0RD_---1LA_0LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_02 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LF0RD_0LE---_1LB1LA_0RB0LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1RF0LD_0RE---_1RB1RA_0LB0RB_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_03 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RF_1LE0LE_0LA1LD_1RA0RG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0LF_1RE0RE_0RA1RD_1LA0LG_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_04 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RF_1LB1LE_0LD1RA_0RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1LF_1RB1RE_0RD1LA_0LA0LG_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_05 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1RF_1LE0LE_0LA1LD_1LG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1LF_1RE0RE_0RA1RD_1RG1LA_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_06 : ~halts (TM_from_str "1RB0RC_0RC1RC_1LD0LG_0RB0LE_0LF---_1RF0RA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1RD0RG_0LB0RE_0RF---_1LF0LA_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_07 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_1RE0LB_1LF0RD_---0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LA_1LE0RB_1RF0LD_---0RG_1RB1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_08 : ~halts (TM_from_str "1RB0RC_1LA---_1RD0LC_0RE1LE_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LD0RC_0LE1RE_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_09 : ~halts (TM_from_str "1RB0RC_1LA---_1RE0LD_1RE0LG_0RF1LF_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE0RD_1LE0RG_0LF1RF_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_10 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_1RE1RD_0LF0LE_1RB1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LG0LD_1LE1LD_0RF0RE_1LB1RG_1RE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_11 : ~halts (TM_from_str "1RB0RC_1LA1LG_1RB1RD_0RE1RA_1RF0LF_1LE0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RG_1LB1LD_0LE1LA_1LF0RF_1RE0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_12 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD0LC_0RB0LG_0RF---_1RA0LC_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD0RC_0LB0RG_0LF---_1LA0RC_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_13 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD0LC_0RB0LG_0RF---_1RA1RG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD0RC_0LB0RG_0LF---_1LA1LG_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_14 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1LG_0LE---_0RF0LB_0RG1RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1RG_0RE---_0LF0RB_0LG1LA_1LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_089_15 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_1RA0RG_0RA1LF_0RF1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_1LA0LG_0LA1RF_0LF1RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_089_16 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_1RA1RG_0RA1LF_1RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_1LA1LG_0LA1RF_1LB1RA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_089_17 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_1RA1RG_0RF1LF_1RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_1LA1LG_0LF1RF_1LB1RA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_18 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RA_1LE0LD_0RC0LF_1LG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LA_1RE0RD_0LC0RF_1RG---_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_19 : ~halts (TM_from_str "1RB0RC_1LB1LA_1RE1LD_0LC---_0RF1RF_1LG0RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RA_1LE1RD_0RC---_0LF1LF_1RG0LE_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_20 : ~halts (TM_from_str "1RB0RC_1LB1RC_0RB0LD_1LE1LA_0LA0LF_---1LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_0LB0RD_1RE1RA_0RA0RF_---1RG_1LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_21 : ~halts (TM_from_str "1RB0RC_1LB1RC_0RB0LD_1LE1LA_1RF0LE_0RG0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_0LB0RD_1RE1RA_1LF0RE_0LG0LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_22 : ~halts (TM_from_str "1RB0RC_1LB1RC_0RB0LD_1LE1LA_1RF0LE_1RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_0LB0RD_1RE1RA_1LF0RE_1LG0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_23 : ~halts (TM_from_str "1RB0RC_1LC---_0RD0LD_1RE0LF_1RA0LG_1RD0LE_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD0RD_1LE0RF_1LA0RG_1LD0RE_0RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_24 : ~halts (TM_from_str "1RB0RC_1LC---_0RD0LD_1RE0LF_1RA1LG_1RD0LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD0RD_1LE0RF_1LA1RG_1LD0RE_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
