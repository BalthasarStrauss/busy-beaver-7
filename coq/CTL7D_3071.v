(* CTL7D_3071.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3071) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3071_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0LG_1LE0RA_0LF0LE_---1LC_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0RG_1RE0LA_0RF0RE_---1RC_1LC1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RB_1LA1RF_1LC1LE_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LB_1RA1LF_1RC1RE_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA1LA_1RC0LD_0RG0RD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA1RA_1LC0RD_0LG0LD_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0LF_1LA0RB_0LF---_1LC0RG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD0RF_1RA0LB_0RF---_1RC0LG_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LD1RD_1LA1RF_1RA1LA_0RG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1RD1LD_1RA1LF_1LA1RA_0LG0LC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA0RA_1LF---_0LG0LD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1LB1LD_1RA0LA_1RF---_0RG0RD_1RD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_06 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LC0RD_1LE1RF_1LA0LA_0RG1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1RC0LD_1RE1LF_1RA0RA_0LG1LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_07 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_0LG1RD_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_0RG1LD_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_08 : ~halts (TM_from_str "1RB0LE_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LC_1RE0LA_0RG1LF_---0RA_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RC_1LE0RA_0LG1RF_---0LA_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE0RD_0RF1RC_1LA0LB_0RG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE0LD_0LF1LC_1RA0RB_0LG0LC_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_11 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_0RE0LA_0LC0LF_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_0LE0RA_0RC0RF_1LA1RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RE0LD_0RB1LG_1LF1RB_---0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LE0RD_0LB1RG_1RF1LB_---0RG_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_---0LD_1RA1LA_1LG1LF_0RA0LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_---0RD_1LA1RA_1RG1RF_0LA0RB_1LF1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_1LB1LA_1RC1RF_0RG---_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LA0RD_1RB1RA_1LC1LF_0LG---_0RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0LD_1RC0RD_0LC0LG_0RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0RD_1LC0LD_0RC0RG_0LA0RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3071_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0LE0LG_1RF0LE_0RA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0RE0RG_1LF0RE_0LA0RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3071_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0LE1LG_1RF0LE_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0RE1RG_1LF0RE_0LA0RC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_18 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD1RC_1LA0RE_0RF0LA_0LD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD1LC_1RA0LE_0LF0RA_0RD0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_19 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD1LB_0LE0LD_1RF1LC_0RG---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD1RB_0RE0RD_1LF1RC_0LG---_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_20 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RC0LD_0LC0RE_1RF0LF_0RA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1LC0RD_0RC0LE_1LF0RF_0LA0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_21 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1LA_0RB1RA_1RF1LE_1RD0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1RA_0LB1LA_1LF1RE_1LD0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_22 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RD0LC_1LA1RG_1RF1LE_0RB1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LD0RC_1RA1LG_1LF1RE_0LB1LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_23 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LC_1RE1LA_1RF1LE_0LD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RC_1LE1RA_1LF1RE_0RD0LE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3071_24 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RG_1RE0LB_1LF0RA_0RB1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LG_1LE0RB_1RF0LA_0LB1RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
