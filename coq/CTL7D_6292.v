(* CTL7D_6292.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6292) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LG_0LC0LF_---1RA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RE0RD_1LA1RG_0RC0RF_---1LA_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1LE---_1LF1RA_1LG0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RD0RB_1RE---_1RF1LA_1RG0RA_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_02 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LE0LD_1LC1RG_0LF0LC_1LA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1RE0RD_1RC1LG_0RF0RC_1RA0RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_03 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LE_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RG_1RF---_0RC0RE_1RF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6292_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_0RD1LG_1LE1RE_0LE1RF_1RC---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_0LD1RG_1RE1LE_0RE1LF_1LC---_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_05 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0RC_0RA0LE_0LF1RB_0LE---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD0LC_0LA0RE_0RF1LB_0RE---_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_06 : ~halts (TM_from_str "1RB0RC_0LB1RC_1RD0LF_1LE0RD_0RA0LB_1LF0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1LD0RF_1RE0LD_0LA0RB_1RF0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_07 : ~halts (TM_from_str "1RB0RC_0LB1RC_1RD0LF_1LE0RD_0RA0LB_1LG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1LD0RF_1RE0LD_0LA0RB_1RG---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_08 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RA_1LE0LF_1LF1LG_1LA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LA_1RE0RF_1RF1RG_1RA0RD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_09 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LA---_0RE0RD_1RF0LF_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_1RA---_0LE0LD_1LF0RF_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_10 : ~halts (TM_from_str "1RB0RD_0RC1LA_1RD0LD_1LE0RG_0LD0LF_0LF1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_1LD0RD_1RE0LG_0RD0RF_0RF1LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_11 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LC1RA_0RE---_0RF0RE_1RG0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_0RC1LA_0LE---_0LF0LE_1LG0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LF_1RA1RF_0LB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RF_1LA1LF_0RB1RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1RE1LG_1LF---_0RG0RD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1LE1RG_1RF---_0LG0LD_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_14 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RA0LB_0RE---_1LF0RF_0LG1RC_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0LA0RB_0LE---_1RF0LF_0RG1LC_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_15 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RA_0LD1RC_0RF0RE_0RB0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LA_0RD1LC_0LF0LE_0LB0RG_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1RA_1RA0LG_1RB0RF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---0RD_1RE1LA_1LA0RG_1LB0LF_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_0RE1LF_1LA0RE_1LG0LC_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_0LE1RF_1RA0LE_1RG0RC_1RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_18 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG1LF_0RA0LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG1RF_0LA0RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_19 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LG_1LE1RC_---0LF_1LA1LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD0RG_1RE1LC_---0RF_1RA1RF_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_20 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LE_1LE0LF_0RB0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD1RE_1RE0RF_0LB0RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_21 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LF1LD_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RF1RD_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE1LF_1RA1LB_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE1RF_1LA1RB_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1LA1LE_1LF0LC_1LA0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1RA1RE_1RF0RC_1RA0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6292_24 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RG0LD_1LE0LC_1LA0LB_1LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LG0RD_1RE0RC_1RA0RB_1RD0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
