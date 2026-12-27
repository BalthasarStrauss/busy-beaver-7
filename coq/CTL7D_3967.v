(* CTL7D_3967.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3967) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_00 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LD0RA_0LF1LE_1RF1LA_0RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RD0LA_0RF1RE_1LF1RA_0LB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_01 : ~halts (TM_from_str "1RB1LD_1RC0LC_1RD1RG_1RE0LF_1LA0RA_0LB0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1LD1LG_1LE0RF_1RA0LA_0RB0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_02 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LE1LC_1RE0RF_0RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RE1RC_1LE0LF_0LG1RF_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RF_1LA0LB_0LA0RF_1RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LF_1RA0RB_0RA0LF_1LG---_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_04 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_1LB1RF_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_1RB1LF_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LC_1RB0LE_1LC0LF_0LB0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RC_1LB0RE_1RC0RF_0RB0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1RB_1LE0LF_0LA---_1LG0LA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1LB_1RE0RF_0RA---_1RG0RA_0RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RF_0LA1LE_0RC1LA_0RG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LF_0RA1RE_0LC1RA_0LG1RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_08 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1LA_1LE1RF_1LC1LF_1LA0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1LD1RA_1RE1LF_1RC1RF_1RA0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA1RB_1LA1LE_1LF0RA_0LG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA1LB_1RA1RE_1RF0LA_0RG---_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_0RB1LC_1RF0LC_1RB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_0LB1RC_1LF0RC_1LB1RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA0RE_1LC0LA_1LE1RA_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA0LE_1RC0RA_1RE1LA_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_0RG0LE_1RA0LD_0LA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_0LG0RE_1LA0RD_0RA1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LF_1LC0LE_1LD---_0LB1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RF_1RC0RE_1RD---_0RB1LG_1LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LC0LA_0LE0LC_1RA1RG_1RG---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RC0RA_0RE0RC_1LA1LG_1LG---_0LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RA_1LF0LE_0LD1LE_0LA0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LA_1RF0RE_0RD1RE_0RA0LF_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3967_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_0LA1LD_1RB0RF_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LE_0RA1RD_1LB0LF_1LE0RE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_17 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RG_1LB1LA_---0LF_0LB0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LG_1RB1RA_---0RF_0RB0LA_0RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_18 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LD_0RE0LC_1LF---_1LG0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RD_0LE0RC_1RF---_1RG0LG_1LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_19 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RC_1LE0LA_1LA1LF_0LG1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LC_1RE0RA_1RA1RF_0RG1RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_20 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_0LG0RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3967_21 : ~halts (TM_from_str "1RB1LE_0LC1LD_0RF0RD_1LE1RC_1LB0LD_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_0LF0LD_1RE1LC_1RB0RD_1LG0LD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_0RE1RB_1LF0RG_0LA1RE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RB1LD_0LE1LB_1RF0LG_0RA1LE_0LF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_23 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE0LB_0LA1LF_0LD1LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RE0RB_0RA1RF_0RD1RB_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3967_24 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1RA0LF_1LG1LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1LA0RF_1RG1RD_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
