(* CTL7D_6454.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6454) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0LG_0LA0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0RG_0RA0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RA_0RF0LF_1RD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LA_0LF0RF_1LD1RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD0LC_1RA1LG_---1RF_0LB0RE_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD0RC_1LA1RG_---1LF_0RB0LE_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1RA1LD_0RB1LE_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LF_1LA1RD_0LB1RE_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD---_0LD1RA_1LG1RA_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD---_0RD1LA_1RG1LA_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0LG_1LE0RA_---0LA_1RB1RC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0RG_1RE0LA_---0RA_1LB1LC_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_06 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LF1LA_1RE---_0RB0RD_0RB0LA_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RF1RA_1LE---_0LB0LD_0LB0RA_0RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_07 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD0LC_1RE1LA_0LF0RE_0RA1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RD0RC_1LE1RA_0RF0LE_0LA1LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_08 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_0RE0RB_1RF1LC_1LA1LF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_0LE0LB_1LF1RC_1RA1RF_0RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_09 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LG_1LE---_0RC1LF_0LG0LC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RG_1RE---_0LC1RF_0RG0RC_1RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_10 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RG_1RF---_0RC0RE_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_11 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LD_1LE1LE_1LF0RA_0LC0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RA0RD_1RE1RE_1RF0LA_0RC0RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RE0LD_1LB1LG_1LE1RA_1RC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_0LE0RD_1RB1RG_1RE1LA_1LC1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0LE_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0RE_1RF---_0RC0RE_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1LE_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1RE_1RF---_0RC0RE_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_15 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RE_1LF0LC_0LA0RB_1LG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD1LE_1RF0RC_0RA0LB_1RG1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_16 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0RC_0RE0LG_1LF---_0LF0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD0LC_0LE0RG_1RF---_0RF0LA_1RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_17 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB1LE_1LE0RF_1RE0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB1RE_1RE0LF_1LE0LG_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RG_0RB1LF_1LF0RA_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LG_0LB1RF_1RF0LA_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_19 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RD1LB_0RE1RD_1RF---_0RA0LB_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0LD1RB_0LE1LD_1LF---_0LA0RB_0RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_20 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE0LF_1RA1LB_1RG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE0RF_1LA1RB_1LG---_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_21 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE1LG_1RF1LB_1RB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE1RG_1LF1RB_1LB0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LD0LC_0RE0RG_1LF0RB_1RB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RD0RC_0LE0LG_1RF0LB_1LB1LG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6454_23 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_1LE0RA_1LC0LF_1LE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_1RA0RB_1RE0LA_1RC0RF_1RE1RG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6454_24 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LA1LD_0RE1LB_1LF1RG_0LF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_0RA1RD_0LE1RB_1RF1LG_0RF1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
