(* CTL7D_3907.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3907) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1LG1RE_1RF0LF_0RC1LA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LF_1RG1LE_1LF0RF_0LC1RA_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RG_1LE1RC_0LA1LF_1LE0LE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LG_1RE1LC_0RA1RF_1RE0RE_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0LD_0LE0LC_1RE1LB_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0RD_0RE0RC_1LE1RB_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1LE1LA_1LA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1RE1RA_1RA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA0LG_1LF0RB_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA0RG_1RF0LB_0RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_0RA0LA_1LA0LF_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_0LA0RA_1RA0RF_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_1LA1RF_1LA0LA_0RG---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_1RA1LF_1RA0RA_0LG---_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RF_1LA0LA_1LD0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA0LF_1RA0RA_1RD0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RB_1LF0LA_0LD0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LB_1RF0RA_0RD0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LD_1LA0RE_0RF0LA_0LD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RD_1RA0LE_0LF0RA_0RD1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA1RF_1LA0LA_0RG---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA1LF_1RA0RA_0LG---_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RC_1LA0RA_1LF0LC_0LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1LC_1RA0LA_1RF0RC_0RG1RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3907_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RF_0RA0LE_0LF0LE_1LA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LF_0LA0RE_0RF0RE_1RA0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LC_0RE0RG_1LF1RA_0LF1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RC_0LE0LG_1RF1LA_0RF1RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RG_1LA0LA_1RB1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LG_1RA0RA_1LB1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_15 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LE0RE_1LB0LB_1LD0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RE0LE_1RB0RB_1RD0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_16 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1RB1LC_0LB0LC_1RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LA_1LB1RC_0RB0RC_1LA1LG_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1LF1LB_1RA0LD_0LA---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LG_1RF1RB_1LA0RD_0RA---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_18 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RA_0RF1RE_1LA0LA_0RG---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LA_0LF1LE_1RA0RA_0LG---_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RC_1LD1RA_1LC0LA_1RG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD1LC_1RD1LA_1RC0RA_1LG---_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RA1LE_1LA0LF_0RG0LB_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LA1RE_1RA0RF_0LG0RB_1LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RG_0LA0LE_0RA1LD_1LA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LG_0RA0RE_0LA1RD_1RA---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_22 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LF_---0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RF_---0LG_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3907_23 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1LE0RE_1LF1RE_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1RE0LE_1RF1LE_0LB1RG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3907_24 : ~halts (TM_from_str "1RB0LF_0LC0LC_1LF1RD_1RE---_0RB0RG_1RC1LA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RC_1RF1LD_1LE---_0LB0LG_1LC1RA_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
