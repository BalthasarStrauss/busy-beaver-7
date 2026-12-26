(* CTL7D_1589.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1589) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_00 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_1LE0LE_0LF0LD_1RF0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RF_1RE0RE_0RF0RD_1LF0LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0RA1RD_1RF0LC_1LE0LD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RG_0LA1LD_1LF0RC_1RE0RD_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_02 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0RA1RD_1RF0LC_1LE0RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RG_0LA1LD_1LF0RC_1RE0LA_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1589_03 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0LE_1LC0RG_0RF0LF_1LD0RC_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0RE_1RC0LG_0LF0RF_1RD0LC_0RA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_04 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RF_1LE0LG_0RF1LD_1RC1RA_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD0LF_1RE0RG_0LF1RD_1LC1LA_0RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_05 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1LC_1LE0RC_0LE1LF_1LA0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1RC_1RE0LC_0RE1RF_1RA0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_06 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RE_1LE0LF_1LF1RC_0LG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LE_1RE0RF_1RF1LC_0RG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_07 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RE_1LE1RG_1LF0LE_0LA1LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LE_1RE1LG_1RF0RE_0RA1RC_0LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_08 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RE_1RE1LF_1RF0RA_1RG0LF_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LE_1LE1RF_1LF0LA_1LG0RF_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_09 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RF_0RE0RD_1LE0LA_0RA1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LF_0LE0LD_1RE0RA_0LA1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_10 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RG_1LE1RB_1LF0LE_0LA0LD_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LG_1RE1LB_1RF0RE_0RA0RD_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_11 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RF_0LA0LB_0LE1RC_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RA_1RD1LF_0RA0RB_0RE1LC_---0LG_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_12 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD0RF_1LA0RG_0RB1LE_1RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1RD0LF_1RA0LG_0LB1RE_1LG---_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_13 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LA1RA_0LE1LD_1RF0LE_0RG---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RA1LA_0RE1RD_1LF0RE_0LG---_0LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LA1RA_0LE1LD_1RF0LE_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RA1LA_0RE1RD_1LF0RE_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_15 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LB1RD_0LA1RA_1LF---_1LG1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RB1LD_0RA1LA_1RF---_1RG1RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_16 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LB1RD_0LA1RA_1LF---_1RF1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RB1LD_0RA1LA_1RF---_1LF1RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_17 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LC1RD_1RG0LE_1LB0LF_0LD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RC1LD_1LG0RE_1RB0RF_0RD0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_18 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0LF_0RA1LG_1RF0RB_0LG---_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0RF_0LA1RG_1LF0LB_0RG---_1RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1589_19 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0RF_1LA0RE_1RF1LE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0LF_1RA0LE_1LF1RE_1LA0RG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_20 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LA_1LE0LA_1LF0LG_1LB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD0RA_1RE0RA_1RF0RG_1RB0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_21 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LA_1LE0LA_1LF0LG_1LB0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD0RA_1RE0RA_1RF0RG_1RB0RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_22 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1LB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1RB0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1589_23 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD1RB_0LE0LB_1LF1RG_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD1LB_0RE0RB_1RF1LG_0RA0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1589_24 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LB1RD_1RE1RG_0LF1LC_0RA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RB1LD_1LE1LG_0RF1RC_0LA1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
