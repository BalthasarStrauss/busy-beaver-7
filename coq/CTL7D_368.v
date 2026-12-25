(* CTL7D_368.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 368) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_00 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD0LG_1RE0LF_1RC0RD_---1LA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD0RG_1LE0RF_1LC0LD_---1RA_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_01 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1LA_1RE---_0RF0RD_1LG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1RA_1LE---_0LF0LD_1RG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_02 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD0RD_1LA0RF_1RD1RB_1RG0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD0LD_1RA0LF_1LD1LB_1LG0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_03 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RB_1LE0RC_1LA0LF_0LG---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LB_1RE0LC_1RA0RF_0RG---_1LC1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_04 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0RE_1LE0LF_1RB0LD_1RG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0LE_1RE0RF_1LB0RD_1LG1RG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_05 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_1LE---_1RG1LF_0LA1LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_1RE---_1LG1RF_0RA1RF_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA1LC_1RE0RA_1LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LE_0RA1RC_1LE0LA_1RD1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE1RA_0LA1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE1LA_0RA1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_08 : ~halts (TM_from_str "1RB0LB_0RC1RF_0RD---_1RE1LD_1LF1RG_1LA0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_0LD---_1LE1RD_1RF1LG_1RA0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_---0LD_1LE0LB_1RF1LE_1RG0RE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_---0RD_1RE0RB_1LF1RE_1LG0LE_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_10 : ~halts (TM_from_str "1RB0LB_1LC0LF_---1RD_1LE1LD_1RF0LB_0RG0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_---1LD_1RE1RD_1LF0RB_0LG0LG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_11 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD0LB_0RA1RE_0RF---_0RC1LG_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LD0RB_0LA1LE_0LF---_0LC1RG_0RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0RC_1LE0RA_1LF1LB_0RE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0LC_1RE0LA_1RF1RB_0LE0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1LA0LA_1RG1LF_0LE1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1RA0RA_1LG1RF_0RE1RD_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD0LC_1RD0LE_1LD0RF_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD0RC_1LD0RE_1RD0LF_1LG---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1RE1LB_1RA0LC_0LG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1LE1RB_1LA0RC_0RG1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_0RA0RF_1RE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF0RD_1RA1RF_0LA0LF_1LE1RG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_17 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE1LG_1LA0LE_1RB0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE1RG_1RA0RE_1LB0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_18 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LB_0LE0LG_0RA1LB_1RB1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RB_0RE0RG_0LA1RB_1LB1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_19 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1RD_1LB0LE_---1LB_0RD1RC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1LD_1RB0RE_---1RB_0LD1LC_1RA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_20 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RG1LD_1LE1RG_0RF0RB_1RB1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LG1RD_1RE1LG_0LF0LB_1LB1LC_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_368_21 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LD0RA_1RE0RF_1LF1RG_1LB1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_0RD0LA_1LE0LF_1RF1LG_1RB1LD_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_22 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RB1LD_1LB0LF_0RG1RF_1LA0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1LB1RD_1RB0RF_0LG1LF_1RA0LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_23 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LC_1RD0RE_1LB1RE_1LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0RC_1LD0LE_1RB1LE_1RG1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_368_24 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0RD_---0RE_0RF0LB_1LA0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG0LD_---0LE_0LF0RB_1RA0RA_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
