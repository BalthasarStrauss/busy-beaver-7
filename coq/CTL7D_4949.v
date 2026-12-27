(* CTL7D_4949.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4949) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_00 : ~halts (TM_from_str "1RB0LA_0RC0RF_0RD1RA_1LE1RD_1LF0LA_0LE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0LD1LA_1RE1LD_1RF0RA_0RE0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_01 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RA_1LB0LG_0LD1LF_0LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD0LA_1RB0RG_0RD1RF_0RA1RB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD1RA_1LE1RD_0LF0LA_1LD---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0LD1LA_1RE1LD_0RF0RA_1RD---_0RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_03 : ~halts (TM_from_str "1RB0LA_1LC---_0LG1LD_0LE0RC_1LF0LC_1RG1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0RG1RD_0RE0LC_1RF0RC_1LG1RF_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_04 : ~halts (TM_from_str "1RB0LA_1LC---_0LG1LD_1RC0LE_1LF0LC_1RG1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0RG1RD_1LC0RE_1RF0RC_1LG1RF_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4949_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1LD_1LE1RG_1RF0LD_0RB0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1RD_1RE1LG_1LF0RD_0LB0LE_---1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LE1LA_0RB0RE_1RF0LC_0RG1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RE1RA_0LB0LE_1LF0RC_0LG1LD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD0LC_1LE1LG_1RB0RF_1RA---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD0RC_1RE1RG_1LB0LF_1LA---_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_08 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD1LC_1RE0LF_1RA1RF_1LB0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD1RC_1LE0RF_1LA1LF_1RB0LE_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_09 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD---_0LG0RE_1LC0RF_1LC1RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD---_0RG0LE_1RC0LF_1RC1LA_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_10 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RE_---1LA_1RA1LB_1LG0RF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LE_---1RA_1LA1RB_1RG0LF_1RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_11 : ~halts (TM_from_str "1RB0LA_1RC1LE_0LD1RF_---1RE_1LB0LB_0RC0RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0RD1LF_---1LE_1RB0RB_0LC0LG_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_12 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1RD1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1LD1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1RE1LF_---1RF_1LA0RG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1LE1RF_---1LF_1RA0LG_1LD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_14 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1RE1LF_---1RF_1LA0RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1LE1RF_---1LF_1RA0LG_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_15 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LA0LD_0RE1RG_1RF---_1LB0LD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RA0RD_0LE1LG_1LF---_1RB0RD_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_16 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LA1RD_0LB0RE_1RG1RF_1LB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RA1LD_0RB0LE_1LG1LF_1RB0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_17 : ~halts (TM_from_str "1RB0LB_0LC1LC_1RE1LD_1RA0RA_1RG0RF_1RE1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1LE1RD_1LA0LA_1LG0LF_1LE1LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4949_18 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RB1LD_1LC0LF_0RC1RE_0LG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_1LB1RD_1RC0RF_0LC1LE_0RG0RD_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_19 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RD1LC_0RE1RD_1LF1RE_0RE1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RG_1LD1RC_0LE1LD_1RF1LE_0LE1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_20 : ~halts (TM_from_str "1RB0LB_0LC1RF_---1RD_1LE0LG_1RA1LD_1RD0RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_---1LD_1RE0RG_1LA1RD_1LD0LC_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_21 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RC_0LA1LE_0RF1LG_---0LA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LC_0RA1RE_0LF1RG_---0RA_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_22 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RC_0LA1LE_1RF1LG_---0RC_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LC_0RA1RE_1LF1RG_---0LC_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_23 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LC_1RE0LF_0RA1RE_1LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RC_1LE0RF_0LA1LE_1RG1RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4949_24 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RA0LD_1LE1LD_1LF---_0RA0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LA0RD_1RE1RD_1RF---_0LA0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
