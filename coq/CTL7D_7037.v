(* CTL7D_7037.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7037) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_00 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_0RF0RG_1LB0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_0LF0LG_1RB0LE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_01 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD1RG_1RE0LA_0RF0RE_1LA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD1LG_1LE0RA_0LF0LE_1RA1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_1RE0RA_1LF---_0LG1LF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LC_1LE0LA_1RF---_0RG1RF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_03 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1RE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1LE1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD0RD_1LE0LG_1RB0RF_1RA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_0RD0LD_1RE0RG_1LB0LF_1LA1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LC0LD_1RE1RD_1RA1LB_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RC0RD_1LE1LD_1LA1RB_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_06 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA0RA_1RE1RC_0RF---_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA0LA_1LE1LC_0LF---_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_07 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_1LB1RC_0RA0RF_---0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_1RB1LC_0LA0LF_---0LG_0LB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7037_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RA_1RE0LE_1LG0RF_1RD0LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LA_1LE0RE_1RG0LF_1LD0RA_0RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_09 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1LB_1RE0LC_1RF---_1LA0RG_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA1RB_1LE0RC_1LF---_1RA0LG_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7037_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RD_1LA0LD_0LF0RF_0RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LD_1RA0RD_0RF0LF_0LB0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_11 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RG_0LE1LA_0LF0RF_1LG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RD1LG_0RE1RA_0RF0LF_1RG---_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7037_12 : ~halts (TM_from_str "1RB0LE_0LC1LE_0LD1LC_0RA1RG_0RF1RE_1RD1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0RD1RC_0LA1LG_0LF1LE_1LD1LA_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7037_13 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RA_0LE0LD_1RF0LB_1RG---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD0LA_0RE0RD_1LF0RB_1LG---_1RB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7037_14 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RE0LD_0LB1RF_0RG1RF_0RC---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LE0RD_0RB1LF_0LG1LF_0LC---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_15 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LD1LC_1RE1LG_---1RF_0RA1RF_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RD1RC_1LE1RG_---1LF_0LA1LF_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RF1LA_0RD1RE_0RB---_0LA1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LF1RA_0LD1LE_0LB---_0RA1RG_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_17 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_1LF1RC_---1RC_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_1RF1LC_---1LC_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7037_18 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LE0RC_1LA1LF_0RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RE0LC_1RA1RF_0LC0RG_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_19 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_1LD1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_1RD1LF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_20 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RB_0RE1LB_1RF---_1LA1LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0LB_0LE1RB_1LF---_1RA1RG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7037_21 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RG0RD_1LE1RC_1LF---_1LA1RD_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_0LG0LD_1RE1LC_1RF---_1RA1LD_0LE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_22 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LC0LD_1LE---_1LF1LB_0RA0LA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RC0RD_1RE---_1RF1RB_0LA0RA_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1RB1LG_0RF1LA_0RF1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1LB1RG_0LF1RA_0LF1LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7037_24 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RD_1RE0RA_1LF1RE_1RD1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LD_1LE0LA_1RF1LE_1LD1RB_---0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
