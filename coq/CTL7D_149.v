(* CTL7D_149.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 149) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_149_00 : ~halts (TM_from_str "1RB1RA_0LC0LB_0RE1LD_1LB1RF_0RA---_0RE0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_0LE1RD_1RB1LF_0LA---_0LE0LG_1LD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_149_01 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD1LC_1LE1RE_1LB0RG_1LE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD1RC_1RE1LE_1RB0LG_1RE1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_149_02 : ~halts (TM_from_str "1RB1RA_0LC0LG_0LF1RD_0RE---_1LC0RA_1RG1LB_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RG_0RF1LD_0LE---_1RC0LA_1LG1RB_0LC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_03 : ~halts (TM_from_str "1RB1RA_0LC0RD_---0RD_1LE1LG_1LF0RA_1RE0LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_---0LD_1RE1RG_1RF0LA_1LE0RB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_04 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LD1LC_0LE1LC_1RF1LG_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0RD1RC_0RE1RC_1LF1RG_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_05 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LD1LC_1LE1LC_1LF0RA_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0RD1RC_1RE1RC_1RF0LA_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_06 : ~halts (TM_from_str "1RB1RA_0LC0RE_1RA1LD_0RB0LD_1RF---_1LG0RA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1LA1RD_0LB0RD_1LF---_1RG0LA_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_07 : ~halts (TM_from_str "1RB1RA_0LC1LG_---1LD_1LE0LF_1RF0LD_0RE0RA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_---1RD_1RE0RF_1LF0RD_0LE0LA_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_149_08 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LB1LE_1LF1LD_1LG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LA_0RB1RE_1RF1RD_1RG---_0RA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_09 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD0LE_1RE0LA_1LC1LB_1RB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD0RE_1LE0RA_1RC1RB_1LB0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_10 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD0LF_0LE---_1RF1LE_1LA0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD0RF_0RE---_1LF1RE_1RA0RG_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_11 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD0LF_0LE---_1RF1LE_1LA0LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD0RF_0RE---_1LF1RE_1RA0RG_1LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_12 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD0LF_0LE---_1RF1LE_1LA0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD0RF_0RE---_1LF1RE_1RA0RG_1LD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LD_1LE1RE_0LC0RF_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD0RD_1RE1LE_0RC0LF_---1LG_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_14 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD---_1RE0RA_0RD1LF_1RG0LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD---_1LE0LA_0LD1RF_1LG0RF_0RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_15 : ~halts (TM_from_str "1RB1RA_0RC1LD_1RD1RF_1LE1LG_0RF0LE_1LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1LD1LF_1RE1RG_0LF0RE_1RD0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_16 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LC1RD_0RF0LE_0LG0LD_1RA---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1RC1LD_0LF0RE_0RG0RD_1LA---_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_17 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC0RD_0LF1LE_1LF1LD_0RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC0LD_0RF1RE_1RF1RD_0LA1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_18 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD0RA_0LE---_1LB0LF_1RG1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RD0LA_0RE---_1RB0RF_1LG1RF_0LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_149_19 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LB_1LF0LE_---0LF_0RG1LF_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RB_1RF0RE_---0RF_0LG1RF_1LF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_20 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LF_1RC0RG_1LD0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RF_1LC0LG_1RD0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_21 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LG_1RB0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RG_1LB0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_149_22 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RD0LB_0RF1RE_0RD---_1RA0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LD0RB_0LF1LE_0LD---_1LA0LA_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_23 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LD0LC_1RE1LG_1RA0RF_0RE---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1RD0RC_1LE1RG_1LA0LF_0LE---_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_149_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE0LG_0RF1LD_0RA0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE0RG_0LF1RD_0LA0RC_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
