(* CTL7D_5352.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5352) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LB_1LD1LA_1RG1RF_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RB_1RD1RA_1LG1LF_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5352_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1RG_1RE1RG_1LF---_0LA0LB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1LD1LG_1LE1LG_1RF---_0RA0RB_1RB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5352_02 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0RE_0LE0RF_1RE1LD_1RG1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0RD0LE_0RE0LF_1LE1RD_1LG1LB_1LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LC_0RE1RG_1RF0LB_0RA1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA1RC_0LE1LG_1LF0RB_0LA1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_1RE0RE_0RA0RD_0LG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RF_1LE0LE_0LA0LD_0RG0RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_05 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD0LB_1LA0RE_1RF---_1RA1RC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD0RB_1RA0LE_1LF---_1LA1LC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_06 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1LE_1RF1LC_0LC1RD_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1RE_1LF1RC_0RC1LD_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_07 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RG_1LE0LA_0LF1LD_0RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LG_1RE0RA_0RF1RD_0LG---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_08 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1LE0LA_1LF1LD_1RA---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1RE0RA_1RF1RD_1LA---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LE_0LC1LD_1RF1LD_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RE_0RC1RD_1LF1RD_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_10 : ~halts (TM_from_str "1RB0LD_0LC1LC_1RF1RD_1RE0LA_0RC1RG_1LF1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RC_1LF1LD_1LE0RA_0LC1LG_1RF1RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_11 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LE0RD_0RB0RA_0LF1LD_1LD0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1RE0LD_0LB0LA_0RF1RD_1RD0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LB_1LE1LB_0RD1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RB_1RE1RB_0LD1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LD_1LE1LB_0RC1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RD_1RE1RB_0LC1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5352_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RF_1LE1LD_1LA0LB_---1RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LF_1RE1RD_1RA0RB_---1LG_0LB0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_15 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD---_1LE0LD_1LA0RE_1LA0RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_0RD---_1RE0RD_1RA0LE_1RA0LG_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_16 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE1RA_0RF1LB_0RA0LB_0RG---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE1LA_0LF1RB_0LA0RB_0LG---_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5352_17 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LB_0RA0LE_1RC1LG_1LD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LA0RB_0LA0RE_1LC1RG_1RD1LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_18 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_1LD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_1RD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_19 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_1LA1RC_1LF0LD_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LE0LD_1RA1LC_1RF0RD_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5352_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LE_1LA0RB_---1RD_0RA0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1RE_1RA0LB_---1LD_0LA0RG_1LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5352_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LC0RD_1LA0LE_1RF0LF_1RG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RC0LD_1RA0RE_1LF0RF_1LG0RA_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RB_0LE0LF_---1LA_1LG0RB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LB_0RE0RF_---1RA_1RG0LB_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5352_23 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1LF0LE_0LC---_1LG0LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LB_1RF0RE_0RC---_1RG0RB_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5352_24 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0LG_1LE0RD_0RF---_1LC1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0LD0RG_1RE0LD_0LF---_1RC1LF_1RB0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
