(* CTL7D_1249.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1249) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_00 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0RA_1RA1LE_0LD0LB_0RG1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0LA_1LA1RE_0RD0RB_0LG1LC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_01 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_---1LE_1LA0LB_0LD0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_---1RE_1RA0RB_0RD0LG_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_02 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_---1LE_1LA0LB_0RG0RB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_---1RE_1RA0RB_0LG0LB_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1249_03 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_0LE0LD_1RE0RA_1LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_0RE0RD_1LE0LA_1RG0RA_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LB1LE_1LC1RA_1LA0LB_0LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0RB1RE_1RC1LA_1RA0RB_0RG0LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_05 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LD0RA_1RG0LE_1RA0LF_1RC1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0RD0LA_1LG0RE_1LA0RF_1LC1RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_06 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD---_1LE1RE_1LA0RA_0LG1RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD---_1RE1LE_1RA0LA_0RG1LG_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_07 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB0RA_1RA1LE_0RF0LD_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RB0LA_1LA1RE_0LF0RD_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_08 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB0RG_1RA1LE_0RF0LD_0LC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RB0LG_1LA1RE_0LF0RD_0RC0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1249_09 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RB_0RF1LE_---0LA_0LG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD0LB_0LF1RE_---0RA_0RG1RA_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_10 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RC_1LE1RB_1RA0LF_1LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD0LC_1RE1LB_1LA0RF_1RG0RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1249_11 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RG_0LA0LE_1RA0LF_0RE0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD0LG_0RA0RE_1LA0RF_0LE0RD_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_12 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LE_0RG1LC_1RA0LF_---0LC_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RE_0LG1RC_1LA0RF_---0RC_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1249_13 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1RE_1LE0RB_0RG0RA_0LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1LE_1RE0LB_0LG0LA_0RC0RD_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_14 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD1LB_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD1RB_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_15 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD1LC_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD1RC_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_16 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RG_1LA0LG_1RD0RD_---1LC_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0LG_1RA0RG_1LD0LD_---1RC_0RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_17 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RG_1RE0LF_1LD1RF_1RD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD1LG_1LE0RF_1RD1LF_1LD0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_18 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LC1LD_1LA0LB_1LG1RA_0LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RC1RD_1RA0RB_1RG1LA_0RG0LB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_19 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RA_0RF0LE_1RA1LD_---0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LA_0LF0RE_1LA1RD_---0RG_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_20 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_0LA1LC_1RA0LF_---1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LB_0RA1RC_1LA0RF_---1RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_21 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1RF1LC_1RA0LF_---1LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LB_1LF1RC_1LA0RF_---1RG_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_22 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RF_1LA1LD_0RB1RE_0LC1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LF_1RA1RD_0LB1LE_0RC1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1249_23 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RG_---1LB_1LA0LF_1LB1LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LG_---1RB_1RA0RF_1RB1RA_0LD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1249_24 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RA_0LG0RB_1LC0LF_1LE0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LA_0RG0LB_1RC0RF_1RE0LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
