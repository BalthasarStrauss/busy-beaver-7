(* CTL7D_5002.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5002) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_00 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LG_0RE1LF_1LD1RE_1LC0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD0RG_0LE1RF_1RD1LE_1RC0LA_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_01 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RC_0LD0LE_1RA1RC_1LE1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LC_0RD0RE_1LA1LC_1RE1LF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_02 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD1LE_1LC---_1LF0LC_1RA0LE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD1RE_1RC---_1RF0RC_1LA0RE_1RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_03 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1LD_1LE1LA_1RF0LD_0RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0RD1RD_1RE1RA_1LF0RD_0LA0LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_04 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LC_1RE1LD_0RF0LB_1RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RC_1LE1RD_0LF0RB_1LA0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_05 : ~halts (TM_from_str "1RB1RG_1LC---_1LF1RD_1RA1RE_0RF1RD_1RC0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RF1LD_1LA1LE_0LF1LD_1LC0RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_06 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LD0LB_1RE0LC_0LF0RD_1LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RD0RB_1LE0RC_0RF0LD_1RD0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_07 : ~halts (TM_from_str "1RB1RG_1LC0LB_---0RD_0RG1LE_1LF0LD_1LD1RF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---0LD_0LG1RE_1RF0RD_1RD1LF_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_08 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1LD_1LE1LD_1RF0LE_1RA1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1RD_1RE1RD_1LF0RE_1LA1RG_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1LG_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5002_10 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE1LD_1LB0RA_0LE1RF_0RD1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE1RD_1RB0LA_0RE1LF_0LD1LA_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_11 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RA---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LA---_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5002_12 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RC0LB_1LE0RG_0LF0LE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LC0RB_1RE0LG_0RF0RE_1LG0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5002_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1LC_1LF0LB_1RG0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1RC_1RF0RB_1LG0RE_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5002_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1LC_1LF0LB_1RG0RC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1RC_1RF0RB_1LG0LC_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5002_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1LD_1LF0LB_1RG0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1RD_1RF0RB_1LG0RE_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_16 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LD0LB_1RE0LC_1RF0RD_---1RA_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RD0RB_1LE0RC_1LF0LD_---1LA_0RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_17 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE0LC_1RF0LC_0RA1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1LE0RC_1LF0RC_0LA1RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_18 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG0LD_1RE0LC_0RF0LC_0LC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LG0RD_1LE0RC_0LF0RC_0RC0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG0LD_1RE0LC_1RF0LC_1LB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LG0RD_1LE0RC_1LF0RC_1RB1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_0RE0LA_1RF1RC_0RB1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_0LE0RA_1LF1LC_0LB1LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_21 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LD_1RA0LC_0RF1RA_0LG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RD_1LA0RC_0LF1LA_0RG1LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_22 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD0LC_1RE0LB_1LE1RF_0RD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_0RD0RC_1LE0RB_1RE1LF_0LD0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LE0LB_1RA1LF_1LE0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RE0RB_1LA1RF_1RE0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5002_24 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LE0LB_1RA1LF_1LE1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RE0RB_1LA1RF_1RE1RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
