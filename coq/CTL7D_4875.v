(* CTL7D_4875.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4875) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_00 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD1RE_0RA1LD_---0RF_1LG0LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD1LE_0LA1RD_---0LF_1RG0RF_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_01 : ~halts (TM_from_str "1RB1LD_0LC0LE_1RE0LD_1RC0LA_1RF---_1RG0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RE_1LE0RD_1LC0RA_1LF---_1LG0LD_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_02 : ~halts (TM_from_str "1RB1LD_0LC0RE_---1LD_1LA0LA_0RE1RF_1LC1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_---1RD_1RA0RA_0LE1LF_1RC1LG_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_03 : ~halts (TM_from_str "1RB1LD_0LC1RE_---1RD_1LA0LA_0RB0RF_1RG1LF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_---1LD_1RA0RA_0LB0LF_1LG1RF_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4875_04 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD0LF_1RE0LA_0LF1RB_1LA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_0RD0RF_1LE0RA_0RF1LB_1RA0RG_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_05 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC1RD_1RE0LA_1RG0LF_---1LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC1LD_1LE0RA_1LG0RF_---1RA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_0LE0LA_1RF0LE_0RA---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_0RE0RA_1LF0RE_0LA---_0LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_07 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC1RD_1RE0LA_1LA1LE_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC1LD_1LE0RA_1RA1RE_---0LG_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_08 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LC1RA_---1LE_1LF1RB_1LA0LF_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RC1LA_---1RE_1RF1LB_1RA0RF_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4875_09 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LC_1RE0LG_0RF0RF_1LA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RC_1LE0RG_0LF0LF_1RA---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_10 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RD1LC_0RF1LE_---0LC_1RA1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LD1RC_0LF1RE_---0RC_1LA1LG_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4875_11 : ~halts (TM_from_str "1RB1LD_1LC0RE_---1LD_0LE1LG_0RA0LF_1RG0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---1RD_0RE1RG_0LA0RF_1LG0RB_1LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RA0LD_1LA0LB_0RF0LC_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0LA0RD_1RA0RB_0LF0RC_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_13 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_0RF1RA_---0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_0LF1LA_---0LG_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_14 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_0RF1RA_---0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_0LF1LA_---0LG_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_15 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_1RF1RA_---1LG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_1LF1LA_---1RG_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_16 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF0LB_0RC0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF0RB_0LC0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_17 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RG0RD_1LE1RE_1LF0RC_1LA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LG0LD_1RE1LE_1RF0LC_1RA0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_0RB0RF_1RG1LF_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RA0RA_0LB0LF_1LG1RF_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_19 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD1LB_0RE0LE_1RG1RB_0RD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD1RB_0LE0RE_1LG1LB_0LD0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_20 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RB_1RE0LA_0RB0LF_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LB_1LE0RA_0LB0RF_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_21 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RB_1RE0LA_0RD0LF_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LB_1LE0RA_0LD0RF_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_22 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RE_1LB0LE_1LF0RG_0LB0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LE_1RB0RE_1RF0LG_0RB0RF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_23 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RB_1LF1LC_1LF1RA_1LG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA0LB_1RF1RC_1RF1LA_1RG1RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4875_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_0RD0RB_0LE1RF_1LF0LG_1LB0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0LD0LB_0RE1LF_1RF0RG_1RB0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
