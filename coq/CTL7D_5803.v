(* CTL7D_5803.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5803) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LB0RC_0RA0LC_0LB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LA0RD_1RB0LC_0LA0RC_0RB0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_01 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD---_0LE0LF_0RB1LD_0RA1LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD---_0RE0RF_0LB1RD_0LA1RG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_02 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RC_0LE1LB_1RA0LD_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD1LC_0RE1RB_1LA0RD_---0LG_0RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_03 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RA0LD_0RE1LB_0RA---_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LA0RD_0LE1RB_0LA---_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_04 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RA0LD_0RE1LB_0RA1RC_0LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LA0RD_0LE1RB_0LA1LC_0RE1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LB_1RB1LD_1LG0RF_1RA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RB_1LB1RD_1RG0LF_1LA0RD_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LD_0LE0LC_1RA0LB_1RG0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RD_0RE0RC_1LA0RB_1LG0LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LB1LD_1LE1RE_0RA0RF_---1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RB1RD_1RE1LE_0LA0LF_---1LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD0LD_0LE0RA_1LB0RC_0RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LD0RD_0RE0LA_1RB0LC_0LG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1LG1RE_0RA0RC_0RD1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1RG1LE_0LA0LC_0LD1LC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_10 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RA1LD_0LE1LE_0RF0LC_0RA1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0LA1RD_0RE1RE_0LF0RC_0LA1LA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_---1LD_1LA1LG_0RA1LE_1RA0LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_---1RD_1RA1RG_0LA1RE_1LA0RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5803_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF1RD_0LF0LE_0RC1LF_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF1LD_0RF0RE_0LC1RF_1LA0RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RE0LD_0LC0LB_0LF0RG_1LG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LE0RD_0RC0RB_0RF0LG_1RG---_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LC_1LE0LC_0RF---_1RG0RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RC_1RE0RC_0LF---_1LG0LF_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_15 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RE_0LE1LD_1RA0LG_---0RD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LE_0RE1RD_1LA0RG_---0LD_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_16 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD1RA_0RC1LE_0LC0LD_0RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD1LA_0LC1RE_0RC0RD_0LG1LC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_17 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD1RE_1LC---_0RA1LF_1RA0LG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD1LE_1RC---_0LA1RF_1LA0RG_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_18 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RG1RD_1LE1RB_1RF1LF_1LC0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_0LG1LD_1RE1LB_1LF1RF_1RC0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5803_19 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LE0LD_1LB1LF_1RF0LB_0RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0RE0RD_1RB1RF_1LF0RB_0LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_20 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LC0LD_1RA1LD_0RB1LF_1LE0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RC0RD_1LA1RD_0LB1RF_1RE0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_21 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD1RA_0LE0LB_1LF0RE_1LB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD1LA_0RE0RB_1RF0LE_1RB1RD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_22 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD1LF_1LE---_1LB0LC_0RA1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD1RF_1RE---_1RB0RC_0LA1RE_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5803_23 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LC0LD_0RA0LE_1LF1LA_1LD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RC0RD_0LA0RE_1RF1RA_1RD0RF_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5803_24 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RA_0LE---_0LB1LB_1LE0RF_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LA_0RE---_0RB1RB_1RE0LF_1RF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
