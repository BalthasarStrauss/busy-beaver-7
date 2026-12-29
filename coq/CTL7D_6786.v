(* CTL7D_6786.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6786) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RD_---0RA_1RA1LF_0LG0RE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LD_---0LA_1LA1RF_0RG0LE_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LA0LE_1RF0LD_1LE0LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_1RA0RE_1LF0RD_1RE0RA_0LG0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6786_02 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_1RE0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_03 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1RE0LA_1LA0RE_0RB1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1LE0RA_1RA0LE_0LB1RG_0RA0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_04 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD0RD_1LE0LF_0RG0RA_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD0LD_1RE0RF_0LG0LA_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_05 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LF_1RA1LC_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RF_1LA1RC_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_06 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LF_1RB0RB_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RF_1LB0LB_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_07 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LG_1RA1LC_0LE0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RG_1LA1RC_0RE0LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_08 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LB_1LE0LG_1LA1LE_0LE1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RB_1RE0RG_1RA1RE_0RE1RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_09 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RD_1LE0LG_1LA1LE_0LE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LD_1RE0RG_1RA1RE_0RE0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6786_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LC1LA_0RG1RE_0RF1RD_0LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RC1RA_0LG1LE_0LF1LD_0RA0RE_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0LC0LE_1RA1LG_0RB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0RC0RE_1LA1RG_0LB1LF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LD1LB_1RE0LB_1RB---_0LD0RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0RD1RB_1LE0RB_1LB---_0RD0LG_0LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB0RD_1RC1LB_0RG0LA_---0LD_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LB0LD_1LC1RB_0LG0RA_---0RD_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_14 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_1RA0RC_1LE1RD_0LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_1LA0LC_1RE1LD_0RE1RG_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6786_15 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0LD_1RE0RB_1RF1RG_1LF0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0RD_1LE0LB_1LF1LG_1RF0RA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_16 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LD_0LE0RE_1LA0LF_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RD_0RE0LE_1RA0RF_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_17 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RB_1LC1RE_0RG0LA_---0LB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0LB_1RC1LE_0LG0RA_---0RB_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_18 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_0RA0LC_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_0LA0RC_1LF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6786_19 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RE_0LE0LA_1LF0RC_1RC0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LE_0RE0RA_1RF0LC_1LC0RF_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_20 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1LE_1LE0RB_1LF0LA_0RD1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1RE_1RE0LB_1RF0RA_0LD1LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_21 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_0RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_22 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD0LC_0RE1LD_0RF0LA_1LF1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD0RC_0LE1RD_0LF0RA_1RF1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_23 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0RB_0LE1RF_1LC---_1LA0LD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0LB_0RE1LF_1RC---_1RA0RD_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6786_24 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LC1RD_1LF0LE_---1RB_1LA1LF_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RC1LD_1RF0RE_---1LB_1RA1RF_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
