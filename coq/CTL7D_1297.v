(* CTL7D_1297.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1297) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1297_00 : ~halts (TM_from_str "1RB1LG_1RC0LB_1LD1RA_---1LE_0LB0LF_1LG0LD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1RD1LA_---1RE_0RB0RF_1RG0RD_1RB0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_01 : ~halts (TM_from_str "1RB1LG_1RC0LB_1LD1RF_1LB0LE_1RB1LA_0RD0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1RD1LF_1RB0RE_1LB1RA_0LD0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_02 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD1RF_0LE0RC_---1LB_1LF0RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1LD1LF_0RE0LC_---1RB_1RF0LA_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_03 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RF_0LE1LD_1LA0LC_0RB1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LF_0RE1RD_1RA0RC_0LB1LF_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_04 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RF_0LE1LD_1LA0LC_0RB1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LF_0RE1RD_1RA0RC_0LB1LF_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_05 : ~halts (TM_from_str "1RB1LG_1RC0LC_1RD0LA_1LE0RC_0LC1RF_---1RE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1LD0RA_1RE0LC_0RC1LF_---1LE_1RA1RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_06 : ~halts (TM_from_str "1RB1LG_1RC0LC_1RD0LG_1LE0RA_0RD1LF_1LE0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1LD0RG_1RE0LA_0LD1RF_1RE0LD_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_07 : ~halts (TM_from_str "1RB1LG_1RC0LC_1RD1RB_1RE0LE_0LF0RD_---1LA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1LD1LB_1LE0RE_0RF0LD_---1RA_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_08 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB---_0RE0LB_1LF1RA_1LD1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RB---_0LE0RB_1RF1LA_1RD1LG_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_09 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RA_1RE1LD_---0RF_0RD1RA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0LA_1LE1RD_---0LF_0LD1LA_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_10 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1RF_---0LE_1LB1RC_1LA0RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1LF_---0RE_1RB1LC_1RA0LG_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_11 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RB_1LB1LE_0LA1LF_0RC1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD0LB_1RB1RE_0RA1RF_0LC1RC_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD1RF_0LE1LD_1RB0LA_---0RE_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD1LF_0RE1RD_1LB0RA_---0LE_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_13 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD1RF_0LE1LD_1RB0LA_---0RE_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD1LF_0RE1RD_1LB0RA_---0LE_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_14 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD1RF_0LE1LD_1RB0LA_---0RE_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD1LF_0RE1RD_1LB0RA_---0LE_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_15 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0LA_1LD1RE_0RF1LF_0LA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0RA_1RD1LE_0LF1RF_0RA0RB_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_16 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0RB_1LA1LD_0RA1LF_1LB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0LB_1RA1RD_0LA1RF_1RB0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1297_17 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0RF_1RE1RC_1LB1RF_0RG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0LF_1LE1LC_1RB1LF_0LG---_0RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_18 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0RG_1LA---_1RF1LE_0RB1RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0LG_1RA---_1LF1RE_0LB1LA_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_19 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_20 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1RD_1LA0RF_0RF1LE_0LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1LD_1RA0LF_0LF1RE_0RA1RF_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_21 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1RD_1LB1RG_1RF0LB_0RA---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1LD_1RB1LG_1LF0RB_0LA---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_22 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LA_0RE1RE_1LF0RD_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_23 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LA_0RE1RE_1LF0RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1297_24 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_1LE1LD_0LA0LE_---0RA_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LF_1RE1RD_0RA0RE_---0LA_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
