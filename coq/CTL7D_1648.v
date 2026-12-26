(* CTL7D_1648.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1648) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_0RA1LB_1RF0LB_1RA1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_0LA1RB_1LF0RB_1LA1RC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_01 : ~halts (TM_from_str "1RB0RE_1RC0LB_1RD0RC_1LA1RG_1RA0LF_1LE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1LD0LC_1RA1LG_1LA0RF_1RE0RE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_02 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RA_1LB1LC_1RC0LC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LA_1RB1RC_1LC0RC_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_03 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LF_1LA1LE_0LC1LC_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0RF_1RA1RE_0RC1RC_0LA0RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_04 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1LF_1LE0LD_1RA0LC_1LG1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1RF_1RE0RD_1LA0RC_1RG1RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_05 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_06 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RC1LE_1LD0LB_0RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1LF_1LC1RE_1RD0RB_0LA0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_07 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1LC_0LF0LA_1LC0RG_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1RC_0RF0RA_1RC0LG_1LA0RC_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1648_08 : ~halts (TM_from_str "1RB0RF_0LC0LG_---1LD_1RE1LB_1LB1LF_1RA0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_---1RD_1LE1RB_1RB1RF_1LA0RD_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0RD_1RC1RG_1LF0LC_1RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE0LD_1LC1LG_1RF0RC_1LA0RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_10 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RD1LC_1LG1RE_0LC1RA_1LF0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LD1RC_1RG1LE_0RC1LA_1RF0RD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_11 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LF0LD_1RE0RD_0LB0RG_1RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1RF0RD_1LE0LD_0RB0LG_1LA0RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_12 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1RC_1RA1LE_1LC0LD_0LE0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1LC_1LA1RE_1RC0RD_0RE0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1648_13 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RB1LC_1RE0RF_1LA1LC_1RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1LB1RC_1LE0LF_1RA1RC_1LG1RB_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_14 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LC_1RE1RA_1LC1LE_1RG1RF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RC_1LE1LA_1RC1RE_1LG1LF_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_15 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_0LE0LD_1RE1LC_0LB1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_0RE0RD_1LE1RC_0RB1LG_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_16 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD0RG_1LE0LC_1LF0LD_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_0LD0LG_1RE0RC_1RF0RD_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_17 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD0LG_1LD0RE_1RC1LA_1LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD0RG_1RD0LE_1LC1RA_1RE1RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_18 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LC_0RF1LF_1LC1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RC_0LF1RF_1RC1LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_19 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0LD_0RE1LG_1LF1RD_1LA1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD0RD_0LE1RG_1RF1LD_1RA1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1648_20 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LA_1RE0LG_1RC1LC_1RD---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RA_1LE0RG_1LC1RC_1LD---_1LA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_21 : ~halts (TM_from_str "1RB0RF_1LB1RC_0LF1RD_1LE0RG_---0LC_1RA0LD_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_0RF1LD_1RE0LG_---0RC_1LA0RD_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_22 : ~halts (TM_from_str "1RB0RF_1LC---_---1LD_0LE0LD_1RF1LE_1RG1RA_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_---1RD_0RE0RD_1LF1RE_1LG1LA_0RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_23 : ~halts (TM_from_str "1RB0RF_1LC---_0RE0RD_1RC0LD_1LF1RA_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LE0LD_1LC0RD_1RF1LA_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1648_24 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LE0LD_1RE0LB_1RA0RD_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RE0RD_1LE0RB_1LA0LD_1LD0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
