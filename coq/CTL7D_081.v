(* CTL7D_081.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 81) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LB0RD_0RB1RE_1LF0RD_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RB0LD_0LB1LE_1RF0LD_0RA0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_01 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LC0LD_1RE1LD_0RF0RC_1RA1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RC0RD_1LE1RD_0LF0LC_1LA1LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_081_02 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LD1LB_1RE1LA_0LA1RF_---1RD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RD1RB_1LE1RA_0RA1LF_---1LD_1LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_03 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_04 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_081_05 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD0LB_1LA0RA_0LC0RF_---0RE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1LD0RB_1RA0LA_0RC0LF_---0LE_1LC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_06 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD1LC_0LB0RE_0RA1RC_---1LA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD1RC_0RB0LE_0LA1LC_---1RA_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_07 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RE0RD_1RB0LC_0RF---_1LG1RC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LE0LD_1LB0RC_0LF---_1RG1LC_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_08 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE0LD_0LE1RF_0RF0LF_0RB1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE0RD_0RE1LF_0LF0RF_0LB1RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE1RD_---0RB_1LA1LF_0LA1RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE1LD_---0LB_1RA1RF_0RA1LA_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE1RD_---0RB_1LA1LF_0LA1RF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE1LD_---0LB_1RA1RF_0RA1LF_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_11 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE1RD_0RB0RB_0RD0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE1LD_0LB0LB_0LD0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_12 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LD1LC_1RE0LA_0RF0RA_---1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RD1RC_1LE0RA_0LF0LA_---1LA_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RD1LE_1RF1RA_---0RE_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LD1RE_1LF1LA_---0LE_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RD1LE_1RF1RA_---0RE_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LD1RE_1LF1LA_---0LE_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RD1LE_1RF1RA_---0RE_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LD1RE_1LF1LA_---0LE_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_16 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF0LD_1LA1RF_1RD---_0RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF0RD_1RA1LF_1LD---_0LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_17 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA0LD_0RE0RG_0LB0RB_---1RD_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA0RD_0LE0LG_0RB0LB_---1LD_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_18 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1LD_1RE1LF_---0RF_1RE1RA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1RD_1LE1RF_---0LF_1LE1LA_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_19 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1LD_1RE1LF_---0RF_1RE1RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1RD_1LE1RF_---0LF_1LE1LA_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_081_20 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LD0LC_0RE1LB_0RF---_1RC1RF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_0RD0RC_0LE1RB_0LF---_1LC1LF_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_21 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LE_1RF0LC_0LD1LG_1RA0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RE_1LF0RC_0RD1RG_1LA0LG_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_22 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RB_0LF1RE_1LD0RE_1LB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LB_0RF1LE_1RD0LE_1RB1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_23 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD0RB_1LE0RD_0LF---_1LB1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD0LB_1RE0LD_0RF---_1RB1RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_24 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD0RB_1LE0RD_0LF---_1LB1LF_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD0LB_1RE0LD_0RF---_1RB1RF_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
