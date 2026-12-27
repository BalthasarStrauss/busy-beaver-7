(* CTL7D_4464.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4464) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF0LD_1RE---_0RE0RB_1RE1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF0RD_1LE---_0LE0LB_1LE1RG_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4464_01 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1RF_1LC0RF_0RF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1LF_1RC0LF_0LF0LG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4464_02 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LA1RD_1RF1RC_0RA0RD_1RA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RA1LD_1LF1LC_0LA0LD_1LA1LG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RD0LD_1LA1LD_0RF1RF_0LG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LD0RD_1RA1RD_0LF1LF_0RG1LB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_04 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD1LC_0RE1RE_0RF0LC_1LG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD1RC_0LE1LE_0LF0RC_1RG1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD---_0RE1LG_0RE1RF_1LD0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1LD---_0LE1RG_0LE1LF_1RD0RA_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_07 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RF1LD_0LE1LC_1RF1LB_1RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LF1RD_0RE1RC_1LF1RB_1LG---_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_08 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD---_1LG0RE_0LA1RF_0LB0RD_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD---_1RG0LE_0RA1LF_0RB0LD_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0LF_1LA0RE_1RD0RC_0RE0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0RF_1RA0LE_1LD0LC_0LE0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LC_1LF0LE_0LG1RF_1RA0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RC_1RF0RE_0RG1LF_1LA0RA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA0RG_0LD1LE_1LF0LE_1RG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1RA0LG_0RD1RE_1RF0RE_1LG---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_12 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RG_0LE1LD_1RE1LF_---1LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LG_0RE1RD_1LE1RF_---1RC_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_13 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1LD_0RC1LG_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LF_0RE1RD_0LC1RG_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_14 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RG_0LE1LD_1RE1LF_---1LC_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LG_0RE1RD_1LE1RF_---1RC_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_15 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LG_1LA1LD_0LF---_0RG1LF_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0RG_1RA1RD_0RF---_0LG1RF_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_16 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RE_1LA0RC_0LD0LF_0RC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LE_1RA0LC_0RD0RF_0LC0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_17 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LD1LC_0RE1LF_1RA0LG_1RE0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0RD1RC_0LE1RF_1LA0RG_1LE0LF_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_18 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LC0LD_0LE1LD_1RF---_1RA0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_1RC0RD_0RE1RD_1LF---_1LA0LB_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_19 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_0RG0RE_1LB0RC_1RF0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_0LG0LE_1RB0LC_1LF0RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_20 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1RA_1LB1LG_0LD0RA_---1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1RD1LA_1RB1RG_0RD0LA_---1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_---0RC_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0LD_---0LC_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_22 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RA_1LE1LF_1RC0LC_1LD---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD0LA_1RE1RF_1LC0RC_1RD---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_23 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD0RA_1RE---_1LF1LE_0LG0LF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD0LA_1LE---_1RF1RE_0RG0RF_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4464_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE1RB_0RA---_1RG1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RC_1LE1LB_0LA---_1LG1LG_1LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
