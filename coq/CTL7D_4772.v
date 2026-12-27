(* CTL7D_4772.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4772) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_1LG1LE_1RB1LA_1RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_1RG1RE_1LB1RA_1LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_1LA1LC_1LC1RG_1RE1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RE_1RA1RC_1RC1LG_1LE1RA_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LA1LE_0RD0LF_1RA0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RA1RE_0LD0RF_1LA0RE_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4772_03 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1RF_1LE1LE_0LF1LC_1RA0RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD1LF_1RE1RE_0RF1RC_1LA0LG_1RD0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_04 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RC_1RB0LE_1RG0LF_1LE0LD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LC_1LB0RE_1LG0RF_1RE0RD_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_05 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LA1LB_0RA1RE_1RF---_0RD1RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RA1RB_0LA1LE_1LF---_0LD1LG_1RF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_06 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LA1LB_0RA1RE_1RF---_0RD1RG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RA1RB_0LA1LE_1LF---_0LD1LG_1LC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_07 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RC_1LA0LC_0RF1RE_1RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LC_1RA0RC_0LF1LE_1LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4772_08 : ~halts (TM_from_str "1RB0LA_0RC1LC_1RD1RG_1LE0RB_1LF0LE_1RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1LD1LG_1RE0LB_1RF0RE_1LA0RD_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LE1LA_0RB0RE_1RF0LC_0RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RE1RA_0LB0LE_1LF0RC_0LG1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4772_10 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE0RC_0RA0LF_0LE1LD_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE0LC_0LA0RF_0RE1RD_0RB0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_11 : ~halts (TM_from_str "1RB0LB_0LC0LA_---1LD_1RE0LA_1RG0RF_1RE1LD_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_---1RD_1LE0RA_1LG0LF_1LE1RD_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_12 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1LE0RC_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1RE0LC_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LD_1LE0RC_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RD_1RE0LC_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_14 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_1RE1LF_1RG1RF_1LA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LE1RD_1LE1RF_1LG1LF_1RA0LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_15 : ~halts (TM_from_str "1RB0LB_1LC---_1LF0RD_1RC0RE_1LB1RC_1LD0LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RF0LD_1LC0LE_1RB1LC_1RD0RG_0RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_16 : ~halts (TM_from_str "1RB0LB_1LC1RB_0RF0LD_1LA0LE_1RC0RG_0RA1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_0LF0RD_1RA0RE_1LC0LG_0LA1LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_17 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE1LD_1LE0RB_1RA0LD_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RE1RD_1RE0LB_1LA0RD_0LE1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_18 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0RG1RE_1RC1RF_---1LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0LG1LE_1LC1LF_---1RA_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_19 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LA_0LA0RE_0LD0RF_0RC---_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD1RA_0RA0LE_0RD0LF_0LC---_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_20 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD0LF_1LE0RF_1LB1LE_---1RA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD0RF_1RE0LF_1RB1RE_---1LA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_21 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LD_1LE1LC_1RF1RG_---1RA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0RD_1RE1RC_1LF1LG_---1LA_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_22 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RC_1LF1LE_1LD0LD_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LC_1RF1RE_1RD0RD_1LG1LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_23 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RE_0RE1LA_---1RF_1LG1RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LE_0LE1RA_---1LF_1RG1LB_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4772_24 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LA0RG_0LE1LD_1RE1LF_---1LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RA0LG_0RE1RD_1LE1RF_---1RC_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
