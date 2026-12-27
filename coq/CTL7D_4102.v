(* CTL7D_4102.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4102) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_00 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RE0LD_1LC0LD_1LA0RE_1LG---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_1LE0RD_1RC0RD_1RA0LE_1RG---_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_01 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LD1LB_1LD0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RD1RB_1RD0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_02 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_0RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_0LG1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_---0RD_1RA0LE_1LD0LG_1RC0LD_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_---0LD_1LA0RE_1RD0RG_1LC0RD_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_0RG1RE_1RB0RB_0LE1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1RA_0LG1LE_1LB0LB_0RE1RC_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LD_1LA1RE_0LC1RG_---0LA_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LD0RD_1RA1LE_0RC1LG_---0RA_0LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4102_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LC_0RA0LD_---1RA_1RG1RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RC_0LA0RD_---1LA_1LG1LF_1RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_1LA0LG_1RA0RF_1RB0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0RD_1RA0RG_1LA0LF_1LB0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LA_1RB0RD_1LG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RA_1LB0LD_1RG1LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_09 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE1RD_1RG1RC_1LA1LE_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE1LD_1LG1LC_1RA1RE_1LG0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1RE1LD_1LA1RF_0RB0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_---0RD_1LE1RD_1RA1LF_0LB0LG_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_11 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LB_0RE1RA_1RC1RG_0LC---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RB_0LE1LA_1LC1LG_0RC---_0RA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA0LB_1LB0RA_0LD0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA0RB_1RB0LA_0RD0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4102_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA1LE_1RF0RC_1RG0RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA1RE_1LF0LC_1LG0LA_0LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_14 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LC_1RE0RB_0LA1RB_1LC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD0RC_1LE0LB_0RA1LB_1RC0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_15 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RF_1LE---_1LB0LB_1RC1RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LF_1RE---_1RB0RB_1LC1LG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_16 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD1RG_1LE0LE_1RA0LC_---0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD1LG_1RE0RE_1LA0RC_---0RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_17 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RC_0LG1LE_1RC1LA_---0LD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LC_0RG1RE_1LC1RA_---0RD_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_18 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1LE_1LA0LC_0LB---_1LC0RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1RE_1RA0RC_0RB---_1RC0LG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1LE_---1RE_0LF0LA_1RG0LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD1RE_---1LE_0RF0RA_1LG0RC_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4102_20 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LC_1RE0LC_0RA1RF_1RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RC_1LE0RC_0LA1LF_1LG---_0RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_21 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RE_1LB0RG_0RA1RA_0LA1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LE_1RB0LG_0LA1LA_0RA1RC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_22 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_0LG0LE_1LA1RC_0LE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_0RG0RE_1RA1LC_0RE0RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4102_23 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LD_1LE0LB_1LA0RC_0LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RD_1RE0RB_1RA0LC_0RG0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4102_24 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1RG_0RE---_1LF0RA_1LA0LA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1LG_0LE---_1RF0LA_1RA0RA_0RE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
