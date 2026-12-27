(* CTL7D_4062.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4062) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1LE_1RF1LC_1RB0LC_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1RE_1LF1RC_1LB0RC_1LG0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0RE_1RE0LE_1LF1LD_0RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0LE_1LE0RE_1RF1RD_0LG0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LA1LE_1RG0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LB_1RE0RD_1RA1RE_1LG0RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_1LE0LE_1LF0LD_1RF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_1RE0RE_1RF0RD_1LF0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RC_0LF1LE_1LA0LA_0RB0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LC_0RF1RE_1RA0RA_0LB0RD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_05 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RB1LC_---1LE_1RF1LG_1RA0RF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LB1RC_---1RE_1LF1RG_1LA0LF_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LA1LD_0RE0LF_1LC1RA_1LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_0RA1RD_0LE0RF_1RC1LA_1RC0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_07 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LF_0RE1RA_1LF1RE_1LF0LA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RF_0LE1LA_1RF1LE_1RF0RA_0RF0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_08 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE1RA_1RA1LF_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RF_0RE1LA_1LA1RF_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RE_0LE0LA_1LA0LD_0RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LE_0RE0RA_1RA0RD_0LG---_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_10 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RF_0LE1LD_1RB0LB_1RC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_1RD1LF_0RE1RD_1LB0RB_1LC0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_11 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4062_12 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LF0RD_1RA1LE_0LB---_1LD1RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RF0LD_1LA1RE_0RB---_1RD1LB_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_13 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LD0LC_0RE0LA_1LA1RA_---1RD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RD0RC_0LE0RA_1RA1LA_---1LD_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1LE0LB_0LF0LG_0RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA1RD_1RE0RB_0RF0RG_0LA0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_15 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD0RD_0LF0LE_0RC1LC_1LG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD0LD_0RF0RE_0LC1RC_1RG0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_16 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_1LE0RE_1RF1LC_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_1RE0LE_1LF1RC_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_17 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD1LB_0RF0RE_1RA1RD_0LA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD1RB_0LF0LE_1LA1LD_0RA0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_18 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_1LE1RA_0LF0LE_1RF1LC_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_1RE1LA_0RF0RE_1LF1RC_1LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4062_19 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RE1LD_1LB0LD_0LB1RF_---1RD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LE1RD_1RB0RD_0RB1LF_---1LD_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_20 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LD0LD_1LE---_1LF1LD_0RA1LB_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RD0RD_1RE---_1RF1RD_0LA1RB_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_21 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_---0RF_1RB0RB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_---0LF_1LB0LB_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_22 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_0RB0LC_1RF0RB_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1RB_0LB0RC_1LF0LB_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_1LB1RF_0RF0LE_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_1RB1LF_0LF0RE_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4062_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LA1RD_---1LE_0RB1LA_1RC0RE_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RA1LD_---1RE_0LB1RA_1LC0LE_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
