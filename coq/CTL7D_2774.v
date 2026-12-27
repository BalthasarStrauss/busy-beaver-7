(* CTL7D_2774.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2774) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_00 : ~halts (TM_from_str "1RB0LB_1LC0LB_---0LD_1RE0LA_1LE1RF_1LD0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_---0RD_1LE0RA_1RE1LF_1RD0LG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_01 : ~halts (TM_from_str "1RB0LB_1LC0LD_0LA1RB_0LG1RE_1LD0RF_0RE0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0RA1LB_0RG1LE_1RD0LF_0LE0LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_02 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0RD_---1RC_1RC1RF_0RG0LB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0LD_---1LC_1LC1LF_0LG0RB_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LG1LD_0LE0LA_1LA---_0RA1RA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RG1RD_0RE0RA_1RA---_0LA1LA_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_05 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RD0LC_0LE---_0LF1LA_1RF0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_0LD0RC_0RE---_0RF1RA_1LF0LG_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RG0LD_1RA0LA_0RF---_0LG1RC_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LG0RD_1LA0RA_0LF---_0RG1LC_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_07 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LA_1RE0LE_0RF0RG_1LG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RA_1LE0RE_0LF0LG_1RG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_08 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RB_1LE1RF_0LB---_0RG0RF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LB_1RE1LF_0RB---_0LG0LF_1LB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_09 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE0LE_0RF0RD_1LG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE0RE_0LF0LD_1RG1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_10 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RA_0LA0LE_1LG0LF_1RD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LA_0RA0RE_1RG0RF_1LD0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2774_11 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LD_1LA0RF_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RD_1RA0LF_1LG0LD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_0RE0RA_1LF0RG_0LB1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_0LE0LA_1RF0LG_0RB1RF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_13 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0RE_0LA1LC_1RF0LC_1LA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD0LE_0RA1RC_1LF0RC_1RA1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_14 : ~halts (TM_from_str "1RB0LC_0LA1LD_1RD0RE_1LE0LF_1RC0LD_1LG0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RD_1LD0LE_1RE0RF_1LC0RD_1RG0LD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_15 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LD1LB_1RE1LG_0RA1RF_0RE---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RA_1RD1RB_1LE1RG_0LA1LF_0LE---_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_16 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD0LD_1LA0RG_1RF---_0RG0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD0RD_1RA0LG_1LF---_0LG0LA_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2774_17 : ~halts (TM_from_str "1RB0LC_0LC0RE_0RG1LD_1LA0LB_1RF1RE_1RC0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0LG1RD_1RA0RB_1LF1LE_1LC0LA_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_18 : ~halts (TM_from_str "1RB0LC_0LC1LG_1LD1LB_1RE0RA_1RC0RF_1RD1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RG_1RD1RB_1LE0LA_1LC0LF_1LD1LF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_19 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_20 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1LG_1LA0RB_1RF1RF_0RF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1RG_1RA0LB_1LF1LF_0LF1LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_21 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1RG_1RE1LF_1RF1RD_1LB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1LG_1LE1RF_1LF1LD_1RB0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2774_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD0LA_1LA1LF_1RF---_0LD0LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_0LD0RA_1RA1RF_1LF---_0RD0RG_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_23 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD0LF_1LE0LB_1LF---_1RA1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_0LD0RF_1RE0RB_1RF---_1LA1RG_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2774_24 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_1RG1RA_0LD1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_1LG1LA_0RD1LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
