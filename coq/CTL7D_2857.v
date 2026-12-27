(* CTL7D_2857.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2857) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_00 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LE_1RE0RD_0LB0LC_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RE_1LE0LD_0RB0RC_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_01 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LA_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RA_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_02 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD0LG_1RE1LE_1LF0RE_0RF0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1RD0RG_1LE1RE_1RF0LE_0LF0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_03 : ~halts (TM_from_str "1RB0RB_1LC0LC_1RD1LB_0RG1RE_1RA1RF_0LD0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1LD1RB_0LG1LE_1LA1LF_0RD0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_04 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA0LD_0RE0LF_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA0RD_0LE0RF_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_05 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1LA_0LF1RE_0RD1LG_1RC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1RA_0RF1LE_0LD1RG_1LC1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_06 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1RD_0RF1LE_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1LD_0LF1RE_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_07 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RD0LB_1RA0RE_1LF1RC_1RE---_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LD0RB_1LA0LE_1RF1LC_1LE---_1LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_08 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LE0RD_1RA1LB_1RD0LF_---0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0RE0LD_1LA1RB_1LD0RF_---0RG_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LC0LE_0LG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RC0RE_0RG0RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_10 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1LG0LD_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1RG0RD_0LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_---1LD_1RA0LE_1RF0LD_1RA1RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_---1RD_1LA0RE_1LF0RD_1LA1LG_1LB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LF_0RB0LG_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RF_0LB0RG_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1RE0LE_0RB0LG_0RF0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1LE0RE_0LB0RG_0LF0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RB0LA_0RB1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LB0RA_0LB1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_0LE0LG_1RF0LE_1RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_0RE0RG_1LF0RE_1LA1RF_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_16 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LE_1RF0RE_0LC1LE_0RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RE_1LF0LE_0RC1RE_0LA0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_17 : ~halts (TM_from_str "1RB0RB_1RC0LF_0LD1RA_1LB1RE_1RD---_0RC1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_0RD1LA_1RB1LE_1LD---_0LC1RG_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2857_18 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0RE_1RA0LE_1LD1RF_0LD---_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD0LE_1LA0RE_1RD1LF_0RD---_1LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_19 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_---0LE_1LG0LF_0RB0LD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_---0RE_1RG0RF_0LB0RD_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_20 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1LF0LG_1LA0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1RF0RG_1RA0LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_21 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LD0RA_1LE0LC_1LF1LD_1RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LD_1RD0LA_1RE0RC_1RF1RD_1LD1LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_22 : ~halts (TM_from_str "1RB0RC_0LA---_1LD0RG_1LE0LE_1LF0LD_0RG1LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD0LG_1RE0RE_1RF0RD_0LG1RB_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2857_23 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1RB_1LE1LB_1LA0LD_0RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD1LB_1RE1RB_1RA0RD_0LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2857_24 : ~halts (TM_from_str "1RB0RC_0LB1LC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
