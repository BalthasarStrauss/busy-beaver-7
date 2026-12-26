(* CTL7D_2209.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2209) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2209_00 : ~halts (TM_from_str "1RB1RG_1RC1RF_0RD0RB_1LE1RE_1LF---_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0LD0LB_1RE1LE_1RF---_1RG0RC_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2209_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LE_0LD0LC_1LA0RE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RE_0RD0RC_1RA0LE_0LG---_1LC0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LE_0RB1LE_1RB0LC_1RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RE_0LB1RE_1LB0RC_1LA1LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LF_1LE0LE_1RF0LD_1RC0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RF_1RE0RE_1LF0RD_1LC0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LF_1LE0LE_1RF0LD_1RC0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RF_1RE0RE_1LF0RD_1LC0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2209_05 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LF_1LE0LE_1RF0LD_1RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RF_1RE0RE_1LF0RD_1LC0LA_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_06 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_07 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RD_1RF0LE_1LD1LC_0LE0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LD_1LF0RE_1RD1RC_0RE0LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_09 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RE_0RF0LE_1LC0LE_1RC1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LE_0LF0RE_1RC0RE_1LC1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_10 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RE_1LA1LC_0RG0LC_---1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LE_1RA1RC_0LG0RC_---1RE_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_11 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0LE0LD_1RE0RB_1RA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0RE0RD_1LE0LB_1LA0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_12 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0LF0LE_1LD0LE_1LG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0RF0RE_1RD0RE_1RG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0RB0LE_1LD0LE_1LG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0LB0RE_1RD0RE_1RG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_14 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0RE0LD_0LC1RF_1LG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0LE0RD_0RC1LF_1RG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_15 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0RE0LD_0LC1RF_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0LE0RD_0RC1LF_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_16 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0RE1LE_1RF0LE_1RA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0LE1RE_1LF0RE_1LA0LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_17 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_1LE0LD_0RB0LD_1LG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_1RE0RD_0LB0RD_1RG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_18 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_1LE0LD_0RB0LD_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_1RE0RD_0LB0RD_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_19 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LE_1RB0LC_0LF0RD_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RE_1LB0RC_0RF0LD_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_20 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LF_0RA0LE_1RA0LF_1RE0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RF_0LA0RE_1LA0RF_1LE0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_21 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RC0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LC0RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_22 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_1RA0LE_0LD1LE_0RD1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_1LA0RE_0RD1RE_0LD1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_23 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD---_1RE1LD_1LE1LF_1LG0LD_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD---_1LE1RD_1RE1RF_1RG0RD_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2209_24 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
