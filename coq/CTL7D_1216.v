(* CTL7D_1216.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1216) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_00 : ~halts (TM_from_str "1RB0RE_0LC---_1LG1LD_1RA0LC_1RF0RD_1LC0RC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RG1RD_1LA0RC_1LF0LD_1RC0LC_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_01 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RA0RD_1LB1LC_1RF---_0RD0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1LA0LD_1RB1RC_1LF---_0LD0LG_1RD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_02 : ~halts (TM_from_str "1RB0RE_0LC0RC_---1LD_0LE0RE_1RF0LF_1RG1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_---1RD_0RE0LE_1LF0RF_1LG1RB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_03 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD0LD_1RE1LG_1LF1RF_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1LD0RD_1LE1RG_1RF1LF_1LA1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_04 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RC0RD_1LB1RD_1RF0LA_1LG0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RE_1LC0LD_1RB1LD_1LF0RA_1RG0RE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_05 : ~halts (TM_from_str "1RB0RE_0LC1RB_0LD1LC_0RE0LF_1LF1RF_1RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LB_0RD1RC_0LE0RF_1RF1LF_1LA0RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_06 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RC_1LE0LF_1RA0LD_1LG1LD_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0LC_1RE0RF_1LA0RD_1RG1RD_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_07 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LB0LF_1RD0RE_---1LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RD1LA_1RB0RF_1LD0LE_---1RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_08 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD0RG_1LE0LA_0LG0LF_1LE---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD0LG_1RE0RA_0RG0RF_1RE---_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_09 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RB_1LA1LF_0LD0LF_0LD1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LB_1RA1RF_0RD0RF_0RD1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1216_10 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LD---_1LE0LF_1RF0LB_0LB0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_0RD---_1RE0RF_1LF0RB_0RB0LG_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_11 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RD_1RA0LD_0LC1RD_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LD_1LA0RD_0RC1LD_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_12 : ~halts (TM_from_str "1RB0RE_0RC1RA_0RD0RG_1LE0LF_0LF0LD_1LA1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0LD0LG_1RE0RF_0RF0RD_1RA1LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_13 : ~halts (TM_from_str "1RB0RE_1LC---_0LG1LD_1RA0LG_1RA0RF_1LB0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RG1RD_1LA0RG_1LA0LF_1RB0RG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_14 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1RD_0RC1LA_0LF1LE_1RG0LD_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RF1LD_0LC1RA_0RF1RE_1LG0RD_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_15 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RG1LD_1RA0LF_0RC0LD_1LD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LG1RD_1LA0RF_0LC0RD_1RD1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_16 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_0LB1LF_1LC1RE_1LG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_0RB1RF_1RC1LE_1RG0RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1216_17 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD0LC_1RA0LB_1RF0RE_1RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RD0RC_1LA0RB_1LF0LE_1LD1LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1216_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB0LG_1RF0LB_1LF1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB0RG_1LF0RB_1RF1LB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_19 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1LE0LB_1LF1RG_0RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1RE0RB_1RF1LG_0LG---_1RC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_20 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LE0LD_1RC0RG_1RA0RF_0LC1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RE0RD_1LC0LG_1LA0LF_0RC1LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RE0LD_1LE0LF_1RA1LE_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LE0RD_1RE0RF_1LA1RE_0RG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_22 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_1RA1RD_1RF0RG_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_1LA1LD_1LF0LG_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_23 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF1RA_1RA0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF1LA_1LA0LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1216_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_1RF0LG_1LA---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_1LF0RG_1RA---_0LA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
