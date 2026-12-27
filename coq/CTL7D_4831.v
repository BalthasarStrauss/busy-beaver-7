(* CTL7D_4831.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4831) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RE_0LA1LD_1LE0RD_0RG0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LE_0RA1RD_1RE0LD_0LG0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RE_0LA1LD_1LE0RD_1LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LE_0RA1RD_1RE0LD_1RD0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_02 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RA1RD_1LE0RC_---0LF_0LG0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LA1LD_1RE0LC_---0RF_0RG0RG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_1LA1RD_1RB1RF_1LD1LF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_1RA1LD_1LB1LF_1RD1RF_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_04 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE0LA_1RA0LA_---0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE0RA_1LA0RA_---0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE0RF_0LA0LD_0RA1RD_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE0LF_0RA0RD_0LA1LD_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_06 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RD_1LE1RC_0LD0LF_1LA0LA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LD_1RE1LC_0RD0RF_1RA0RA_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1LB1RC_1LE1LF_1LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1RB1LC_1RE1RF_1RD1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1LB1RC_1LF1LF_1LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1RB1LC_1RF1RF_1RD1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_09 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1RE---_0RF1RF_1LC0RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1LE---_0LF1LF_1RC0LB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_10 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD1LA_1RE---_1RF0LC_1LA1RB_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD1RA_1LE---_1LF0RC_1RA1LB_1RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_11 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD1LB_0RF0RE_---0LC_1LC1RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD1RB_0LF0LE_---0RC_1RC1LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_12 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LF0RD_1LC1RE_0RD1RC_1LA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RF0LD_1RC1LE_0LD1LC_1RA1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_0RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_0LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_15 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_16 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LB1RF_1RE---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RB1LF_1LE---_1LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_17 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LF1RD_---1RB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RF1LD_---1LB_1LB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_18 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_19 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0RA_---0RF_1RA0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0LA_---0LF_1LA0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_20 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0RB_1RC1LD_1LF0LC_1LA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE0LB_1LC1RD_1RF0RC_1RA0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_21 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0RB_1RC1LD_1LF0LC_1LA0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE0LB_1LC1RD_1RF0RC_1RA0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4831_22 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LB_1LE0LG_1RF---_1LB0RA_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RB_1RE0RG_1LF---_1RB0LA_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_23 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB1RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4831_24 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_1LB1RD_1RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_1RB1LD_1LB1RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
