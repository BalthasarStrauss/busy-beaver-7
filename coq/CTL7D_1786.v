(* CTL7D_1786.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1786) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_00 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RD_1LE0LC_1RA1LD_1LF0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LD_1RE0RC_1LA1RD_1RF0LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_01 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RD_1LE1LG_1RF1LD_0RG0RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LD_1RE1RG_1LF1RD_0LG0LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_02 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_1LE0LC_1RA1LD_0LD1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LG_1RE0RC_1LA1RD_0RD1LG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_03 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_1LE0LC_1RA1LD_0LD1RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LG_1RE0RC_1LA1RD_0RD1LG_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_04 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RD_1LE0RA_0LA1LE_1RG0LF_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD0LD_1RE0LA_0RA1RE_1LG0RF_1LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_05 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LC_1RE1LG_0RF0RA_0LF0LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RC_1LE1RG_0LF0LA_0RF0RC_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_06 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LC_1RE1LG_0RF0RA_0LF0LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RC_1LE1RG_0LF0LA_0RF0RC_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_07 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD---_0LE0LB_1RF0LF_0RG1LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD---_0RE0RB_1LF0RF_0LG1RG_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_08 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1LD_1LE0LC_1RA0LD_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1RD_1RE0RC_1LA0RD_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_09 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1LD_1LE0LC_1RA0LD_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1RD_1RE0RC_1LA0RD_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_10 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1RE1RB_1LC1LB_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1LD0RE_1LE1LB_1RC1RB_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_11 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1RE1RB_1LC1LB_0LG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1LD0RE_1LE1LB_1RC1RB_0RG---_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_12 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1RE1RB_1LC1LB_1LF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1LD0RE_1LE1LB_1RC1RB_1RF0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_13 : ~halts (TM_from_str "1RB1RF_0RC0LB_0RD---_1RE0RE_1LA1RB_1RG1LF_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_0LD---_1LE0LE_1RA1LB_1LG1RF_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_14 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0LD_1LE1LC_1RA0LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0RD_1RE1RC_1LA0RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_15 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0RA_1LE0LC_0RA0LB_---0RG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0LA_1RE0RC_0LA0RB_---0LG_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_16 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0RA_1LE0LC_0RA1LD_---0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0LA_1RE0RC_0LA1RD_---0LG_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_17 : ~halts (TM_from_str "1RB1RF_0RC0LC_0LD0RG_1RE1LA_1LD1RA_0RB1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_0RD0LG_1LE1RA_1RD1LA_0LB1RF_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_18 : ~halts (TM_from_str "1RB1RF_0RC0LD_0RD0RF_1LD0LE_0LA1RC_0RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_0LD0LF_1RD0RE_0RA1LC_0LG0LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_19 : ~halts (TM_from_str "1RB1RF_0RC0LD_0RD0RF_1LD0LE_0LA1RC_1RG0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_0LD0LF_1RD0RE_0RA1LC_1LG0LB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_20 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA1RA_0LE1LD_1RF0LE_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RA1LA_0RE1RD_1LF0RE_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_21 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD---_1LE1LE_1RA0LB_0RG0RD_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD---_1RE1RE_1LA0RB_0LG0LD_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1786_22 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_0LE1LD_1RB1LB_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LA_0RE1RD_1LB1RB_0LA1LG_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_23 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RE_1LB0LA_0RF0RD_0LB1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LE_1RB0RA_0LF0LD_0RB1RG_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1786_24 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RE_1LB0LA_0RF0RD_0LB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LE_1RB0RA_0LF0LD_0RB1LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
