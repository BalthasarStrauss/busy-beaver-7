(* CTL7D_5380.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5380) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD1RG_1LE1LF_---1RF_1LB0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD1LG_1RE1RF_---1LF_1RB0RD_1LG0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_01 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RF_1LE1LD_0RD0LA_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LF_1RE1RD_0LD0RA_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD1LA_1LD1LE_0RB1LF_0LA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD1RA_1RD1RE_0LB1RF_0RA0RG_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RF_1LE1LD_1LE0LA_---0RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LF_1RE1RD_1RE0RA_---0LG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_04 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1RF_1LE1LD_1LE0LA_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1LF_1RE1RD_1RE0RA_---0LG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_05 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LC0LA_0LF1RE_---0RB_0LG1LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RC0RA_0RF1LE_---0LB_0RG1RF_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5380_06 : ~halts (TM_from_str "1RB1LD_1LC1LA_---1RD_1LF0RE_1RD0RG_0LA0LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_---1LD_1RF0LE_1LD0LG_0RA0RD_0LB0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_07 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RA1LB_1RE1RC_0RG1RF_1RB0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0LA1RB_1LE1LC_0LG1LF_1LB0LD_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_08 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RA1LB_1RE1RC_0RG1RF_1RD0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0LA1RB_1LE1LC_0LG1LF_1LD0LD_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_09 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RA1LB_1RE1RC_0RG1RF_1RF0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0LA1RB_1LE1LC_0LG1LF_1LF0LD_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_10 : ~halts (TM_from_str "1RB1LD_1LC1LF_0RA0LB_0LE---_1RC0RF_0LD1RG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_0LA0RB_0RE---_1LC0LF_0RD1LG_0LE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1LF_1LG1RE_---0RF_1LC1RB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA1RF_1RG1LE_---0LF_1RC1LB_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1LF_1LG1RE_---0RF_1LC1RB_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA1RF_1RG1LE_---0LF_1RC1LB_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_13 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RB_0LA1RE_0LF0RC_---1LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD1LB_0RA1LE_0RF0LC_---1RG_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1RB1LE_0LF1RA_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1LB1RE_0RF1LA_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_15 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA1LC_0LG0RE_1RF1LE_---0RB_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA1RC_0RG0LE_1LF1RE_---0LB_0LC1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5380_16 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RG_0RE1LE_0RB0LC_1RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA1LG_0LE1RE_0LB0RC_1LA1LD_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RG_0LD1LE_1LF---_0LA0LG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LG_0RD1RE_1RF---_0RA0RG_0LB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_18 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA0RF_0LC1RC_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA0LF_0RC1LC_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_19 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA0RF_1LF1RC_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA0LF_1RF1LC_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_20 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA1RF_0LC1RC_---0RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA1LF_0RC1LC_---0LG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5380_21 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RF0RD_0LE1RC_1LA0LE_0RG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LF0LD_0RE1LC_1RA0RE_0LG1RD_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_22 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LA1LA_1LC1RF_1RB1LC_---1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0RA1RA_1RC1LF_1LB1RC_---1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_23 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LA1LA_1LE1RF_1RB1LC_---1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0RA1RA_1RE1LF_1LB1RC_---1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5380_24 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RG_1LE1RA_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LG_1RE1LA_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
