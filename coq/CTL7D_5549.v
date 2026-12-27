(* CTL7D_5549.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5549) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_00 : ~halts (TM_from_str "1RB1LB_0LC0LA_0LG0LD_0RE1LA_1LD0RF_1RE1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0RG0RD_0LE1RA_1RD0LF_1LE1LF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_01 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD0RD_0RE1LA_1LA1RE_1LG1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1LD0LD_0LE1RA_1RA1LE_1RG1RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LA1LD_1LA0LF_0RG1RF_1RA1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RA1RD_1RA0RF_0LG1LF_1LA1LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_03 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD0RD_0RE1LA_1LB1RE_0LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LD0LD_0LE1RA_1RB1LE_0RG0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_04 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD0RD_0RE1LA_1LB1RE_1LG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LD0LD_0LE1RA_1RB1LE_1RG0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_05 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_0LE0LB_---1LF_1LA1LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_0RE0RB_---1RF_1RA1RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_06 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_1LE0LB_---1LF_1LA0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_1RE0RB_---1RF_1RA0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_07 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RC_1LE0LA_---1LA_0RG1LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LC_1RE0RA_---1RA_0LG1RF_0RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_08 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD0RF_1LE0LG_0LE1RA_0LB---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD0LF_1RE0RG_0RE1LA_0RB---_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_09 : ~halts (TM_from_str "1RB1LB_0RC0RD_0RD0RF_1LE1RD_0LA1LG_0RG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LD_0LD0LF_1RE1LD_0RA1RG_0LG---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_10 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LF_---0LA_0LG1LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RB1LC_0RE0RF_---0RA_0RG1RA_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_11 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LG_---0LF_1RB0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RB1LC_0RE0RG_---0RF_1LB0LB_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5549_12 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD1RC_1LA1RF_---1LD_0RG0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1LD1LC_1RA1LF_---1RD_0LG0RD_1LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_13 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD1RE_1LC1LA_---1RF_0RB0RC_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_0RD1LE_1RC1RA_---1LF_0LB0LC_1RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_14 : ~halts (TM_from_str "1RB1LB_1LC---_0RE1LD_0RA0LC_0RG1RF_1RD1RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0LE1RD_0LA0RC_0LG1LF_1LD1LG_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_15 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LB1RC_0LG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RB1LC_0RG0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_16 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RG1LC_---0RD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_17 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RD0LB_1LA1RE_1RF1RD_---0LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_0LD0RB_1RA1LE_1LF1LD_---0RE_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5549_18 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA1RD_0RG1RC_1LF0LA_0LC---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA1LD_0LG1LC_1RF0RA_0RC---_0RG0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5549_19 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RC0RD_1LE1RD_0LG1LA_1RC0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0LC0LD_1RE1LD_0RG1RA_1LC0RE_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_20 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD1RA_1LE0RE_1RF1LE_---1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD1LA_1RE0LE_1LF1RE_---1LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_21 : ~halts (TM_from_str "1RB1LB_1RC0RB_1RD0RA_1RE1RG_1LF0LE_1LB1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1LD0LA_1LE1LG_1RF0RE_1RB1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_22 : ~halts (TM_from_str "1RB1LC_0LA1LB_1LD0LG_0RE1LG_1RF0LD_1RB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1RD0RG_0LE1RG_1LF0RD_1LB1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_23 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LF1LD_1RE0RE_0RB0LA_0LD1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_1RF1RD_1LE0LE_0LB0RA_0RD1RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5549_24 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LF_0LE1LA_1LA0LD_1LG---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0RF_0RE1RA_1RA0RD_1RG---_0LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
