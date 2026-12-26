(* CTL7D_2114.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2114) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_00 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_1LA1LC_1LB---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_1RA1RC_1RB---_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LA_1RF0RE_1RD---_1LG1LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0RA_1LF0LE_1LD---_1RG1RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2114_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LB0RG_1LB1LE_---0LA_1LD0RC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RB0LG_1RB1RE_---0RA_1RD0LC_0LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_---0RE_1LF1RB_1LA0LA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_---0LE_1RF1LB_1RA0RA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1RA_---1LE_0LG0RC_0LC0RB_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1LA_---1RE_0RG0LC_0RC0LB_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_05 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_0RF0LE_---1RF_1LA1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD1RC_0LF0RE_---1LF_1RA1LD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_06 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0LB0RE_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0RB0LE_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_07 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RA1RD_0RE---_0LF1RA_1LF0LB_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_0LA1LD_0LE---_0RF1LA_1RF0RB_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LE1RD_0RC1RF_0RF---_1LG0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RE1LD_0LC1LF_0LF---_1RG0LG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1RE1LA_1LC0LC_0LB1LE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1LE1RA_1RC0RC_0RB1RE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_0RE1LA_1LF0LB_1RC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_0LE1RA_1RF0RB_1LC---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RG_1LE1LD_0LF0LC_1RB---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LG_1RE1RD_0RF0RC_1LB---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2114_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LE_1RC0LA_1LA0LF_---1LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RE_1LC0RA_1RA0RF_---1RE_1LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0RC_0LE0LB_1LG1LF_0LD---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0LC_0RE0RB_1RG1RF_0RD---_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_14 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RG_1RE0RA_1RF0RG_0LC---_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LG_1LE0LA_1LF0LG_0RC---_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_15 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD0LE_1LC0RF_1RF---_1LA1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD0RE_1RC0LF_1LF---_1RA1RC_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_16 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1LF_0RE1RF_1LC---_1LG1RA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD1RF_0LE1LF_1RC---_1RG1LA_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_17 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD0RF_0LB---_1LF0LG_0LA1LF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD0LF_0RB---_1RF0RG_0RA1RF_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_18 : ~halts (TM_from_str "1RB0LG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_19 : ~halts (TM_from_str "1RB0LG_1LC---_1RD1LC_1LE0RC_0RB1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD1RC_1RE0LC_0LB1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE0RC_1RD1LE_1LA---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE0LC_1LD1RE_1RA---_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LD_0RB1LA_1LA---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RD_0LB1RA_1RA---_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_22 : ~halts (TM_from_str "1RB0LG_1LC1LC_1RD0LC_1RE0RC_1LA0RF_1RD---_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_1LD0RC_1LE0LC_1RA0LF_1LD---_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_23 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD1RD_0LF0RE_0RB1LC_0LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD1LD_0RF0LE_0LB1RC_0RA0RC_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2114_24 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LC0LD_1LA1RG_0RF---_1RB0RC_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RC0RD_1RA1LG_0LF---_1LB0LC_1RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
