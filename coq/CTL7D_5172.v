(* CTL7D_5172.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5172) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_00 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1RC_1LA0LF_0LC1LF_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD1LC_1RA0RF_0RC1RF_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5172_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LE1LA_1RG0RB_0LF---_0LA0RD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RE1RA_1LG0LB_0RF---_0RA0LD_0RG1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_02 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LD1LD_1RB1LF_0RG1RF_1RA0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RD1RD_1LB1RF_0LG1LF_1LA0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LD1LB_0RA0RE_1RD0LF_1LG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1RD1RB_0LA0LE_1LD0RF_1RG---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_04 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0RB_1RE1RG_1LF0LA_---0LD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD0LB_1LE1LG_1RF0RA_---0RD_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5172_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RD_0LA0RG_---1LF_1LD0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LD_0RA0LG_---1RF_1RD0RG_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_06 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LB1RG_1RB0RE_1RF0LF_1LA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RB1LG_1LB0LE_1LF0RF_1RA1RF_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_0LB0LE_1RA0LF_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LG_0RB0RE_1LA0RF_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5172_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RF_1LA1RD_1LD0LA_1RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LF_1RA1LD_1RD0RA_1LD1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5172_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RF_0LD1LA_0LA0LE_---0RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD1LF_0RD1RA_0RA0RE_---0LG_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_10 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RE_0LE0RF_0LB1LE_1RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LE_0RE0LF_0RB1RE_1LE1LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5172_11 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LA_0LE1RA_1RA0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LB_0LD1RA_0RE1LA_1LA0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5172_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RA1LA_0LE0LG_0RB0LF_1LB0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LA1RA_0RE0RG_0LB0RF_1RB0RD_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_13 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1LC_1LE0LA_0LF0LD_1LG0RE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1RC_1RE0RA_0RF0RD_1RG0LE_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_14 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD0RB_1LD1LE_0LA---_1LG0RA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_0LD0LB_1RD1RE_0RA---_1RG0LA_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_15 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0LD_1LE0LC_1RA---_0LD1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE0RD_1RE0RC_1LA---_0RD1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5172_16 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RG_0LD0LE_1LB1RF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LG_0RD0RE_1RB1LF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_17 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0RG_1LE1LD_1LF0LE_1RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD0LG_1RE1RD_1RF0RE_1LB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_18 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD0RE_0LA1LD_1RD1RA_---0LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD0LE_0RA1RD_1LD1LA_---0RG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LD_1LE1RA_0LA1LF_0LB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RD_1RE1LA_0RA1RF_0RB0LC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5172_20 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1RC_1RE0RG_1LF---_1LB1LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1LC_1LE0LG_1RF---_1RB1RA_1LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5172_21 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RA1LA_---1RE_0LF0RE_1RA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LA1RA_---1LE_0RF0LE_1LA0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_22 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RA_0LE1RA_0LF1LE_0LG1RF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LA_0RE1LA_0RF1RE_0RG1LF_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_23 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RF_0LD1LE_1RC0LE_0RG1RA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LF_0RD1RE_1LC0RE_0LG1LA_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5172_24 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0LF_1RE1RC_1LC0RD_1LD1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD0RF_1LE1LC_1RC0LD_1RD1RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
