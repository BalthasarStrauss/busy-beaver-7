(* CTL7D_3764.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3764) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_00 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RF_0RA1RE_1LF1RD_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LF_0LA1LE_1RF1LD_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_01 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RF_1LA0LC_0RG0RD_1LC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LF_1RA0RC_0LG0LD_1RC0LA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_02 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_0LA0LF_1LD1LG_1RA1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_0RA0RF_1RD1RG_1LA1RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_03 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1LD1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1RD1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_04 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_05 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RD1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_06 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_07 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0RB0RA_0RF1LB_---1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_0LB0LA_0LF1RB_---1LG_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE---_1LF0LB_1LC1LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE---_1RF0RB_1RC1RE_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1LD_1LA0LC_0RF0LD_1LB0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1RD_1RA0RC_0LF0RD_1RB0LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC0RG_0LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_1LA0LG_1LF0LB_0LD0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_1RA0RG_1RF0RB_0RD0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3764_12 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_0RE0LD_0LF1RG_1LB1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_0LE0RD_0RF1LG_1RB1RE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LD0LD_1RA0LE_0LF1RG_1LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RD0RD_1LA0RE_0RF1LG_1RC0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA1LA_0RG0LC_---1RD_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RB_1LA1RA_0LG0RC_---1LD_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_15 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_0LE0LC_1RF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RC_0RE0RC_1LF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LA1LE_0LG0LF_1RD0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RA1RE_0RG0RF_1LD0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA0LD_1LE---_1RB1LG_0RE0RG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RA0RD_1RE---_1LB1RG_0LE0LG_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_18 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RE0LD_1LB1LD_1RA0LF_1RC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0LE0RD_1RB1RD_1LA0RF_1LC1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3764_19 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1LB_1LE1RG_1LF0RC_---0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD1RB_1RE1LG_1RF0LC_---0RA_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_20 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0LD_1RA0LC_1RF0RA_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD0RD_1LA0RC_1LF0LA_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_21 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LF_1RG0RA_0LB---_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0RF_1LG0LA_0RB---_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_22 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LB1RE_1RC1LC_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RB1LE_1LC1RC_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_23 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LD1LC_1RD1LE_---1LF_1RB0RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LA_1RD1RC_1LD1RE_---1RF_1LB0LG_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3764_24 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD1RB_1LE0LG_0LA0RA_1LB---_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD1LB_1RE0RG_0RA0LA_1RB---_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
