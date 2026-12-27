(* CTL7D_4452.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4452) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_00 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD0RE_0LE1LC_1LA0RG_1RG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD0LE_0RE1RC_1RA0LG_1LG0LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_01 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LA1LD_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LC_1RD1LE_---1LF_1LA0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RC_1LD1RE_---1RF_1RA0LG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_03 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD1LC_1RD1LB_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_0RD1RC_1LD1RB_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RD1LE_---1LF_1LA0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RC_1LD1RE_---1RF_1RA0LG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_05 : ~halts (TM_from_str "1RB0LD_0RC0RE_0RD---_1LE1LA_1LF0RG_0LG1LD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_0LD---_1RE1RA_1RF0LG_0RG1RD_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RE_1LA1LG_0RF1RB_---1LD_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LE_1RA1RG_0LF1LB_---1RD_0RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RG_1LA0LE_0RF1RE_1RD1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LG_1RA0RE_0LF1LE_1LD1RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LE1LD_0RC1LF_---1LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RE1RD_0LC1RF_---1RC_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RE_1LA0RC_0LD0LF_1RE0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LE_1RA0LC_0RD0RF_1LE0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RB0RE_1LB1RG_0RD1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1LB0LE_1RB1LG_0LD1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_11 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1RB_1LE1LG_1LA1RE_---0LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD1LB_1RE1RG_1RA1LE_---0RD_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_12 : ~halts (TM_from_str "1RB0LG_0LC---_1RA1LD_1RE0LF_0RE0RC_0LF1LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LA1RD_1LE0RF_0LE0LC_0RF1RG_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_13 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RF1LD_1LA1RG_1LC1LE_1RB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LF1RD_1RA1LG_1RC1RE_1LB1LF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_14 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LC1LA_0RD0RE_1RF---_1LF0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RC1RA_0LD0LE_1LF---_1RF0RC_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_15 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RC0LE_---1LA_1LB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LB_0LC0RE_---1RA_1RB0LG_1LF0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_16 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA1LB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA1RB_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_17 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RD0LD_1RA0LG_0RE1LF_1LE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LD0RD_1LA0RG_0LE1RF_1RE0RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_18 : ~halts (TM_from_str "1RB0RB_1LC1LC_1LG0LD_1RE---_0RE1RF_1LA0LC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RC_1RG0RD_1LE---_0LE1LF_1RA0RC_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_19 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RF0LD_1RE0LB_1RA1RG_1RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LF0RD_1LE0RB_1LA1LG_1LD0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_20 : ~halts (TM_from_str "1RB0RC_1RC0LA_0LD1LG_1LD0LE_0LF1LE_1RA---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_0RD1RG_1RD0RE_0RF1RE_1LA---_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_21 : ~halts (TM_from_str "1RB0RD_0RC0RC_1LD0RF_1LE0LD_0LF0LD_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LC_1RD0LF_1RE0RD_0RF0RD_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_22 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD0LE_1LE0LA_0LF1RG_0RB0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD0RE_1RE0RA_0RF1LG_0LB0RB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_23 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1RB_1RA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1LB_1LA---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4452_24 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RG_0LA1LA_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LG_0RA1RA_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
