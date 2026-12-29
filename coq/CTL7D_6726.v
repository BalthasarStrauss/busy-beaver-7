(* CTL7D_6726.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6726) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_00 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RD0LD_1RG1LE_1LA0LF_0RA---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1LC_0LD0RD_1LG1RE_1RA0RF_0LA---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6726_01 : ~halts (TM_from_str "1RB0LD_1LC0LC_1LF1RA_1LB1LE_1RC0RE_0LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_1RF1LA_1RB1RE_1LC0LE_0RA0RG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6726_02 : ~halts (TM_from_str "1RB0LD_1LC0LC_1LF1RA_1LB1LE_1RC0RE_0LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_1RF1LA_1RB1RE_1LC0LE_0RA0RG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6726_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE0LD_1LB0LB_0RA0RF_0RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE0RD_1RB0RB_0LA0LF_0LA1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_04 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RD1LB_0RA1RE_---0LB_0LC1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_1LD1RB_0LA1LE_---0RB_0RC1LG_0LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LE1LA_1LF0LE_1RE0RB_0RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RE1RA_1RF0RE_1LE0LB_0LD0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_06 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RF1RD_1LG0LE_---0RB_1LD1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LF1LD_1RG0RE_---0LB_1RD1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LF1RD_1LG1LE_---0RF_---1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1RF1LD_1RG1RE_---0LF_---1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6726_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1LD_0RE0LG_1LF0RF_1LC0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RA1RD_0LE0RG_1RF0LF_1RC0LE_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RG_0RC1LE_0LF0LE_1RB---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LG_0LC1RE_0RF0RE_1LB---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA1RG_1RE0LC_0RF0LB_1LC0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA1LG_1LE0RC_0LF0RB_1RC0LA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_11 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB1RD_1RF0LG_0RB1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD0LE_1RB1LD_1LF0RG_0LB1LE_---0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_12 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB1RD_1RF0LG_0RB1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD0LE_1RB1LD_1LF0RG_0LB1LE_---1RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_13 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RE_1LB1RD_1RF1LG_0RB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LE_1RB1LD_1LF1RG_0LB1LE_---0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_14 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RE_1LB1RD_1RF1LG_0RB1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LE_1RB1LD_1LF1RG_0LB1LE_---1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6726_15 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RF_1RE1LE_0LA0LE_0RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA1LF_1LE1RE_0RA0RE_0LG---_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_16 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD0RG_0LA0LE_1LA0LF_1LB---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD0LG_0RA0RE_1RA0RF_1RB---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_17 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RG_0RE0RG_1LF---_0LB1LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LG_0LE0LG_1RF---_0RB1RF_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_18 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RC_0LD0LE_0LF0LG_1RF0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LC_0RD0RE_0RF0RG_1LF0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_19 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RC_0LE0LE_---0LF_0LG0LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LC_0RE0RE_---0RF_0RG0RB_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_20 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RF_0RF1LE_1LB0LE_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LF_0LF1RE_1RB0RE_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_1LF0LE_1LA---_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_1RF0RE_1RA---_1RG0RC_1RA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LE1LD_0RF0LF_0RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RE1RD_0LF0RF_0LB1RG_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6726_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_0RF1RE_0LA---_0LC1RF_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_0LF1LE_0RA---_0RC1LF_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6726_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF1LE_1LC---_0RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF1RE_1RC---_0LG0RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
