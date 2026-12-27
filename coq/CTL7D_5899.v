(* CTL7D_5899.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5899) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_00 : ~halts (TM_from_str "1RB1LD_1RC1LE_1RD0LA_0RE0RD_1LF1LG_0LF1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1LD0RA_0LE0LD_1RF1RG_0RF1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_01 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RG_---0LE_1LF1LE_0RC1RB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LG_---0RE_1RF1RE_0LC1LB_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0RF_---0LE_1RA0LG_1RE1LE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0LF_---0RE_1LA0RG_1LE1RE_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD1RF_0LA1LE_---0RA_0RG1LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD1LF_0RA1RE_---0LA_0LG1RF_1LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_04 : ~halts (TM_from_str "1RB1LE_0LC0RC_0LD0RD_1LA1RD_1LF1LG_0RD---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_0RD0LD_1RA1LD_1RF1RG_0LD---_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_05 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LB1RD_1RC1RF_0LA0LB_1RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RB1LD_1LC1LF_0RA0RB_1LD1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_06 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RF_1RA0LE_---1LB_0LB1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LF_1LA0RE_---1RB_0RB1LG_1RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD---_0LA1RF_0LE1RA_1LF0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD---_0RA1LF_0RE1LA_1RF0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF1LD_1LG0LD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF1RD_1RG0RD_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA0RE_0LF0LG_1LC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA0LE_0RF0RG_1RC0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5899_10 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD1RC_1LD0LA_1RF0LF_1LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD1LC_1RD0RA_1LF0RF_1RG0RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_11 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RA_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LA_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_12 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD0RF_1LA1LB_0LE1RA_---0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD0LF_1RA1RB_0RE1LA_---0LG_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_13 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD---_0RA1LE_1LF0LG_0LA0LD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD---_0LA1RE_1RF0RG_0RA0RD_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5899_14 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD---_0LA0RF_1LA0LF_0LD1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD---_0RA0LF_1RA0RF_0RD1LG_0LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_15 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LA_0LF0LD_0RA0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RA_0RF0RD_0LA0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_16 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC1RD_0RF0LE_1LA1LF_0LA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RC1LD_0LF0RE_1RA1RF_0RA0RG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_17 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0RF_1LA0LG_0LC---_0RA1LC_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0LF_1RA0RG_0RC---_0LA1RC_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_18 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RA_1LE1LD_0LF0LA_---1RB_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LA_1RE1RD_0RF0RA_---1LB_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_19 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RG0LD_0RE1LA_0RF---_1RC0RF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LG0RD_0LE1RA_0LF---_1LC0LF_1RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5899_20 : ~halts (TM_from_str "1RB1LE_1LC0LC_1LE0LD_1LB0RD_0RF0LG_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1RE0RD_1RB0LD_0LF0RG_1RD1LF_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_21 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LA_0LF0LG_0LC1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA1RA_0RF0RG_0RC1LC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_22 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF0LD_0LE1LG_0RB1LD_1LA1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LF0RD_0RE1RG_0LB1RD_1RA1LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5899_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_0RC0LD_1LA1RC_---1RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE0RD_0LC0RD_1RA1LC_---1LG_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5899_24 : ~halts (TM_from_str "1RB1LE_1LC1LA_0LC1RD_1RE0RD_0RB0RF_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_0RC1LD_1LE0LD_0LB0LF_1LG0LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
