(* CTL7D_7009.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7009) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD1LA_0LE0RG_---0LF_1LC1LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD1RA_0RE0LG_---0RF_1RC1RG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_01 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LG_0LE0RE_1LA0LF_1LD---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RG_0RE0LE_1RA0RF_1RD---_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1RE_0LC1LC_0LG1RF_---0RA_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1LE_0RC1RC_0RG1LF_---0LA_0RA0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_03 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD1RE_1RA0LC_0RF0RD_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD1LE_1LA0RC_0LF0LD_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_04 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RE1RD_---1LB_1LE0RF_1RA0RG_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LE1LD_---1RB_1RE0LF_1LA0LG_1LF1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LA0RF_1LF0LE_0RF1RB_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_1RA0LF_1RF0RE_0LF1LB_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_06 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1RD_1RE0RA_1LA1RG_0LA0LD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1LD_1LE0LA_1RA1LG_0RA0RD_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LE1RD_0LF0RE_1LA0LB_1LG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RE1LD_0RF0LE_1RA0RB_1RG0LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1RE0LG_0LE1RA_---1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1LE0RG_0RE1LA_---1LE_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_0RC0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_11 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LE0RE_0LG0RF_0RB0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RE0LE_0RG0LF_0LB0RD_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LF0RD_1LE1RD_1RA0LB_1LD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0RF0LD_1RE1LD_1LA0RB_1RD0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LC1LD_1LE1RB_0RA0RC_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RC1RD_1RE1LB_0LA0LC_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_14 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0LE_1LD1LE_1LE0LA_0RG0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0RE_1RD1RE_1RE0RA_0LG0LF_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_15 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LE_0RA0LC_1LD0LD_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1RE_0LA0RC_1RD0RD_0LE1LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_16 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RE_1LD1LA_---0RF_0RD0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LB_1LD0LE_1RD1RA_---0LF_0LD0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_17 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_1RA1LB_1LA0RD_1LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_1LA1RB_1RA0LD_1RE1LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_18 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB0LD_1LA1RE_0LF1LG_0RB1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB0RD_1RA1LE_0RF1RG_0LB1RE_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_19 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_1LG1LA_---0RF_0RD0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LE_1RG1RA_---0LF_0LD0RD_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7009_20 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD---_1LE1RG_0RG1LF_0LE0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RB_0RD---_1RE1LG_0LG1RF_0RE0RB_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_---0RA_1RE1RE_1LF1LC_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_---0LA_1LE1LE_1RF1RC_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_22 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_0LE1LB_0LB1LA_0RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD0LF_0RE1RB_0RB1RA_0LF1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_23 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG1RE_---0LF_0RG0RF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG1LE_---0RF_0LG0LF_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7009_24 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE0LD_1RA1RC_1RD0LE_0RG---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RE0RD_1LA1LC_1LD0RE_0LG---_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
