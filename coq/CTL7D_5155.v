(* CTL7D_5155.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5155) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_00 : ~halts (TM_from_str "1RB1LD_0LC0RE_0RA1LC_1RE0LF_1RG1RA_1RB1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_0LA1RC_1LE0RF_1LG1LA_1LB1RE_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_0LD1RG_1LE0RG_---1LF_1RD0LA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0RD1LG_1RE0LG_---1RF_1LD0RA_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5155_02 : ~halts (TM_from_str "1RB1LD_0RC1RA_0LD1RG_1LE0LA_1RF1LE_---0LB_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0RD1LG_1RE0RA_1LF1RE_---0RB_1LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5155_03 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD---_1RE1LA_0RG0LF_1RA0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD---_1LE1RA_0LG0RF_1LA0RD_0LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_04 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RA_1LA0RA_0RC0LB_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LA_1RA0LA_0LC0RB_1LG0LE_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_05 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LE0RB_0RE---_0RF0LB_1RC1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_1RE0LB_0LE---_0LF0RB_1LC1LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RA_1LE0RF_1LB0RA_---1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LA_1RE0LF_1RB0LA_---1LG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_07 : ~halts (TM_from_str "1RB1LD_1RC1LC_0LD0LB_1RE0LD_1RF0RD_1LC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RC_0RD0RB_1LE0RD_1LF0LD_1RC0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_08 : ~halts (TM_from_str "1RB1LE_0LC0LE_1LA0RD_1LE0RF_1LB1RD_1RG0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_1RA0LD_1RE0LF_1RB1LD_1LG0LE_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RE_0LA0LG_0LF1RB_1LC1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LE_0RA0RG_0RF1LB_1RC1RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RA_1LC0RB_1RG0LF_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1LA_1RC0LB_1LG0RF_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RA_1LC1RB_0LA0LF_1LG---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1LA_1RC1LB_0RA0RF_1RG---_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5155_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD1RE_1LA---_1LF0RG_0LA1LD_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD1LE_1RA---_1RF0LG_0RA1RD_1RE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_13 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1RF_1LB0RF_0LB0LE_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1LF_1RB0LF_0RB0RE_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5155_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA0RC_1LF0LD_1LA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_0RA0LC_1RF0RD_1RA0RG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_15 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LF0RB_0RA1RE_0RF---_0RG0LB_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RD_1RF0LB_0LA1LE_0LF---_0LG0RB_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_16 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD0LC_0LE0LD_1RF0RF_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD0RC_0RE0RD_1LF0LF_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_17 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RA_1LD0LA_0RD1LA_0LG1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LA_1RD0RA_0LD1RA_0RG1RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RB_1LA1LF_---1LD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LB_1RA1RF_---1RD_1LA0RG_0RF1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_19 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_1LA0LB_1LD0LA_0RG0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1LD1LF_1RA0RB_1RD0RA_0LG0LD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_20 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RE_1RE0LE_1LA1LC_0RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LE_1LE0RE_1RA1RC_0LG0RA_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5155_21 : ~halts (TM_from_str "1RB1LF_0LC0LA_1RD0LC_1RE0RC_1LB0RG_0LC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1LD0RC_1LE0LC_1RB0LG_0RC0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5155_22 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RD1LA_0LE1LG_1RA0LF_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LD1RA_0RE1RG_1LA0RF_1RB0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5155_23 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RA1LA_0LE0RD_0RB0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LA1RA_0RE0LD_0LB0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5155_24 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RA1LA_0LE1LE_0RB0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LA1RA_0RE1RE_0LB0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
