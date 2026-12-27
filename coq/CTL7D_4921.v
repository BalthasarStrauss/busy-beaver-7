(* CTL7D_4921.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4921) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_00 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1RG_1RE1LD_1RF0LE_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1LG_1LE1RD_1LF0RE_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4921_01 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_0RG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_0LG1RB_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4921_02 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_1RG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_1LG1RB_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_03 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LE_1RB0LC_1LC1RC_1RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RE_1LB0RC_1RC1LC_1LG---_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_04 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1LB0LG_0RE---_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1RB0RG_0LE---_0LD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_05 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RB_0LE1LE_0RF0LD_0RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LB_0RE1RE_0LF0RD_0LG0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4921_07 : ~halts (TM_from_str "1RB0RG_0LC0LA_---0LD_1RE0LG_1RF0RD_1LC1RB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---0RD_1LE0RG_1LF0LD_1RC1LB_1RD1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4921_08 : ~halts (TM_from_str "1RB0RG_0LC0RE_---1RD_1LE1RA_1LA1LF_1RA0LE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_---1LD_1RE1LA_1RA1RF_1LA0RE_1LC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA1LD_1RD0LE_1RA0LF_1LC1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA1RD_1LD0RE_1LA0RF_1RC1LB_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_10 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LE1LD_0RE1LG_---0LF_1LA0LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LG_1RE1RD_0LE1RG_---0RF_1RA0RC_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4921_11 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RC_1LE1RB_1LF0LE_1RB0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LC_1RE1LB_1RF0RE_1LB0RC_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_12 : ~halts (TM_from_str "1RB0RG_0LC1RC_0RA1RD_1LE1LF_0RB1LB_1RF0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_0LA1LD_1RE1RF_0LB1RB_1LF0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_13 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RA1LD_1RE1LF_---0LF_1LB1LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_1LA1RD_1LE1RF_---0RF_1RB1RC_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_14 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LF1LD_1LE1LF_0RB1RA_0LD1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RF1RD_1RE1RF_0LB1LA_0RD1RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4921_15 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD1RC_0LE0LC_1RA0LE_0LA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RD1LC_0RE0RC_1LA0RE_0RA0LD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_16 : ~halts (TM_from_str "1RB0RG_0RC---_1LC1RD_1LF0LE_1RC0LD_1RA1LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RC1LD_1RF0RE_1LC0RD_1LA1RD_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_17 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LC_1LE1LC_1RA1LF_1RA1RD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RC_1RE1RC_1LA1RF_1LA1LD_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_18 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LF_1RE0RC_1LF1RA_1LC0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RF_1LE0LC_1RF1LA_1RC0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_19 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RA_1LB0LE_1LB1LF_1LE1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD1LA_1RB0RE_1RB1RF_1RE1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_20 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RA_1LB0LE_1LB1LF_1LE1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD1LA_1RB0RE_1RB1RF_1RE1LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_21 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_1LB0LA_0LF1LE_0LD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_1RB0RA_0RF1RE_0RD0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_22 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB1LF_1LB0LD_1LD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1RB1RF_1RB0RD_1RD1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_23 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_1LE0LE_1RF0LD_1RA0RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_1RE0RE_1LF0RD_1LA0LA_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4921_24 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RA_1LB1LG_0LF1LF_---0LD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD1LA_1RB1RG_0RF1RF_---0RD_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
