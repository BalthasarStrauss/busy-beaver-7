(* CTL7D_6691.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6691) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_00 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LF0RE_1RF0RA_1RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RF0LE_1LF0LA_1LB0RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_01 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_1RA0RE_1RF0RA_0LG1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD1RB_1LA0LE_1LF0LA_0RG1RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_02 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LD0LC_0RE1RF_1LE1RD_0RB0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1RD0RC_0LE1LF_1RE1LD_0LB0RA_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6691_03 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LA1LA_1LF1RE_1LA0RD_1RF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_0RA1RA_1RF1LE_1RA0LD_1LF0LG_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_04 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB0LE_0RG0LA_1LB0RF_1RB---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RB0RE_0LG0RA_1RB0LF_1LB---_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD0LC_0RE0RB_0LB1RF_1RA---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LD0RC_0LE0LB_0RB1LF_1LA---_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6691_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LC1LD_---0LE_1LF0RG_1RG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RC1RD_---0RE_1RF0LG_1LG0RF_1RB0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LG_1LA0RF_0LF---_1RB1RD_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RG_1RA0LF_0RF---_1LB1LD_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6691_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RA0LD_0LB0LC_1RE1RC_1RG---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0LA0RD_0RB0RC_1LE1LC_1LG---_0LC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_09 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD---_0LA0RF_1LA0LD_1RG1LC_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD---_0RA0LF_1RA0RD_1LG1RC_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RF0LA_1LB0LC_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LF0RA_1RB0RC_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_11 : ~halts (TM_from_str "1RB1LF_0RC0RA_0RD0RC_0RE0LG_1LF---_0LF1LA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_0LD0LC_0LE0RG_1RF---_0RF1RA_1RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0LC_1LC0RE_0LC0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0RC_1RC0LE_0RC0RE_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0LC_1LC0RE_0LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0RC_1RC0LE_0RE0RE_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_14 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RE0RD_0LF0LE_1LD1RG_0RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LE0LD_0RF0RE_1RD1LG_0LC0RE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_15 : ~halts (TM_from_str "1RB1LG_0LC1RB_1LE0RD_1LB0RC_1RD0LF_1LA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LB_1RE0LD_1RB0LC_1LD0RF_1RA0RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_16 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LD1RC_1RF1LE_1LC0LF_1LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RD1LC_1LF1RE_1RC0RF_1RG0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6691_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA1LD_0LB0LE_1LF0LG_---1LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA1RD_0RB0RE_1RF0RG_---1RG_1LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_0RA1LG_0LF0LG_0RG0LC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---0RD_0LA1RG_0RF0RG_0LG0RC_1RD1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE1LG_0LC1LE_0RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE1RG_0RC1RE_0LA0RF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6691_20 : ~halts (TM_from_str "1RB1RC_0LC0RG_0RE1LD_1LE0LD_1RA0RF_1LG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_0LE1RD_1RE0RD_1LA0LF_1RG0LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_21 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD0RA_0LE1LG_1LB1LE_---0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD0LA_0RE1RG_1RB1RE_---0RC_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_22 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD0RA_0LE1LG_1LB1LE_---0LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD0LA_0RE1RG_1RB1RE_---0RE_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_23 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0LD_---0RE_0LF1RA_1LG0RB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_0LF0RD_---0LE_0RF1LA_1RG0LB_1RA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6691_24 : ~halts (TM_from_str "1RB1RD_0LC0RD_0RE0LD_1LB0RF_1RF0RG_1LA1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LD_0LE0RD_1RB0LF_1LF0LG_1RA1LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
