(* CTL7D_3215.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3215) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1RD_---0RB_0LA0LF_1LG1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RE1LD_---0LB_0RA0RF_1RG1RA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3215_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF1LD_1LE1LF_1LA1LA_0RG---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF1RD_1RE1RF_1RA1RA_0LG---_1LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE0LD_1LE0LF_1LA1RA_1LG---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LE0RD_1RE0RF_1RA1LA_1RG---_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_0LC1LC_1LA0LA_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_0RC1RC_1RA0RA_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1RD0RE_1LA0LG_1LE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1LD0LE_1RA0RG_1RE0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_05 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_0LE1LA_1LB---_1LA1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_0RE1RA_1RB---_1RA1RF_0LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RB1LD_1RE1LA_---1LF_1RC1LF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LB1RD_1LE1RA_---1RF_1LC1RF_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA1LD_1LE1RA_1LA0RC_1RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA1RD_1RE1LA_1RA0LC_1LA0LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_1LE1RB_0RD0LF_0RG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_1RE1LB_0LD0RF_0LG1RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_09 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LG1LD_0RE0RF_---1RD_1LB0RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RG1RD_0LE0LF_---1LD_1RB0LF_1RA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LG_1RE1LD_1RF0RD_1LA1LF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RG_1LE1RD_1LF0LD_1RA1RF_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RE_---1LC_1RF1LE_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LE_---1RC_1LF1RE_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA1LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3215_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LA_1LA0LD_1RF0RE_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RA_1RA0RD_1LF0LE_1LA0LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LE_1LF0LE_1LB1LC_0LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RE_1RF0RE_1RB1RC_0RG---_1LA1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_15 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LE_1RF0LE_0LD1LC_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RE_1LF0RE_0RD1RC_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_16 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LA0RA_1RD---_0LB0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0LD1RF_1RA0LA_1LD---_0RB0RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_17 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LB_1LE0LD_1RC1LG_1RF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RB_1RE0RD_1LC1RG_1LF0LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_18 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD0RE_1RB1LA_0RF1RB_1LB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD0LE_1LB1RA_0LF1LB_1RB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_19 : ~halts (TM_from_str "1RB0LD_0LC0LB_1LD1RC_0LF1LE_1LA0RD_1RF0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RB_1RD1LC_0RF1RE_1RA0LD_1LF0LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3215_20 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RE0LD_1LA1RG_0RF---_0RD0RB_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_1LE0RD_1RA1LG_0LF---_0LD0LB_1RB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_21 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LC1LD_1LA0LA_1RG0RF_1LA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0RC1RD_1RA0RA_1LG0LF_1RA---_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3215_22 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RE_1RC0LG_1RF0LE_1RC0RB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LE_1LC0RG_1LF0RE_1LC0LB_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_23 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1LA_1LA1LD_---1RF_0RG0LC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1RA_1RA1RD_---1LF_0LG0RC_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3215_24 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0LA_1LE1LF_0RB1RD_---1LA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0RA_1RE1RF_0LB1LD_---1RA_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
