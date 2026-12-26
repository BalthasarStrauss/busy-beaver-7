(* CTL7D_1277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1277_00 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LD1LD_0RA0RE_1LB1RF_0RG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_0RD1RD_0LA0LE_1RB1LF_0LG0LE_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_---1RD_1LB1LA_1LF0LD_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_---1LD_1RB1RA_1RF0RD_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0LB1LF_0LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0RB1RF_0RG0RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_---0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_---0LD_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_04 : ~halts (TM_from_str "1RB1LE_1LC1LB_0LG1RD_0RF0LE_1LA0RD_1RE0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0RG1LD_0LF0RE_1RA0LD_1LE0RG_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_05 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1LA1RE_0LG0RF_1LE0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1RA1LE_0RG0LF_1RE0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_06 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RD1LB_0RF0RE_0LG0LC_1RA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1LD1RB_0LF0LE_0RG0RC_1LA1LD_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RA_1LE0LD_1LF0LA_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LA_1RE0RD_1RF0RA_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1LA0LA_0LF1LD_0RC0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_1RA0RA_0RF1RD_0LC0RF_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_1LB1LE_1LG0LF_1LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_1RB1RE_1RG0RF_1RB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0RA_1LE1LD_1RC1LF_---0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0RD0LA_1RE1RD_1LC1RF_---0RG_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1277_11 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RF_1LA0LB_0LG0RC_---0RD_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1LF_1RA0RB_0RG0LC_---0LD_0LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1277_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RB_---0LA_0LF0LG_0RB1RC_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LB_---0RA_0RF0RG_0LB1LC_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RF_---0LA_1RF0LC_1LA0RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LF_---0RA_1LF0RC_1RA0LG_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_15 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RE_1LF0RG_0LA0LB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LE_1RF0LG_0RA0RB_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_16 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RE_1LE1RG_0LA1LF_0LA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LE_1RE1LG_0RA1RF_0RA1RD_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_17 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LD1LG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_18 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LB_0LE1RD_0RF1RA_1LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RB_0RE1LD_0LF1LA_1RG0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_19 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1LE_1LE1RB_1LA0LC_0LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1RE_1RE1LB_1RA0RC_0RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1277_20 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1RB_0RE1LA_1RF---_1LG0LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD1LB_0LE1RA_1LF---_1RG0RA_1LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_21 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD0LA_1LE1RD_1LB1LF_1LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1LD0RA_1RE1LD_1RB1RF_1RC1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1277_22 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RF_1LE0RG_0LA0LD_1RB0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LF_1RE0LG_0RA0RD_1LB0LE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_23 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RA_0LE---_1RA1LE_0RC0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD1LA_0RE---_1LA1RE_0LC0RA_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1277_24 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD0LA_0RE1RE_1LA1RD_0LG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD0RA_0LE1LE_1RA1LD_0RG0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
