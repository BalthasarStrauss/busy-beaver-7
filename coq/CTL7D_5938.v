(* CTL7D_5938.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5938) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_00 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LF_---0RD_0LA1LA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1RE0RF_---0LD_0RA1RA_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_01 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1RC0LE_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1LC0RE_0RA1RF_1RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RG_0LE0LD_0RA1LF_1LE1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LG_0RE0RD_0LA1RF_1RE1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD0LB_1RD1RE_---0RA_0LC0RB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD0RB_1LD1LE_---0LA_0RC0LB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_04 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LF0RD_1LB1RD_0LA0LB_1RG---_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1RF0LD_1RB1LD_0RA0RB_1LG---_0LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_0LE1LE_1RF0LC_1LG1LF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_0RE1RE_1LF0RC_1RG1RF_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_1LE0LF_0LB---_0RA1LF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_1RE0RF_0RB---_0LA1RF_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_0RE0RE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE1RD_0LE0LE_1RF0RC_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0RD1LE_1RD0LC_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_0LD1RE_1LD0RC_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_10 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_1LF1LB_---0LD_0RA1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LE_1RF1RB_---0RD_0LA1RF_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_0RF0LE_0RE1LB_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LA_0LF0RE_0LE1RB_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_12 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RB_1LF0LE_0RF0LD_1RC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1LB_1RF0RE_0LF0RD_1LC0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA1RG_0RA0LF_0RD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA1LG_0LA0RF_0LD1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LA1LC_0RG1RF_1LF1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RA1RC_0LG1LF_1RF1RD_---0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LB1LD_0RG0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RB1RD_0LG0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_0RG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_0LG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC0LF_0LG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_0LB1RE_1LC0RF_0RG0LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF0RD_0LB1LA_0RF0RE_1LD0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RF0LD_0RB1RA_0LF0LE_1RD0LG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5938_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RD_1LF0LA_1RF0LB_---0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LD_1RF0RA_1LF0RB_---0LG_0LB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0RE_0RA1RE_0LF0LG_---1RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA0LE_0LA1LE_0RF0RG_---1LA_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_21 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LA1LD_1LA0LF_0RG1RF_1RA1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RA1RD_1RA0RF_0LG1LF_1LA1LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_22 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RB0LE_1LA0LG_1RB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LB0RE_1RA0RG_1LB0LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_23 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0RE_1LA1LG_0LD1RB_1RE0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0LE_1RA1RG_0RD1LB_1LE0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5938_24 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_1LE0LG_---0LF_1RB0RB_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RB1LC_1RE0RG_---0RF_1LB0LB_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
