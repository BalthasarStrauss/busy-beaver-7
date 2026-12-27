(* CTL7D_5510.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5510) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RF1RD_1RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_1LC0RA_1LF1LD_1LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_01 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LA1RF_0LA0LE_0LG1RB_1RC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RA1LF_0RA0RE_0RG1LB_1LC1LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_02 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RG_0RE1LA_1LF0LB_0LA---_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1LD0LG_0LE1RA_1RF0RB_0RA---_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_03 : ~halts (TM_from_str "1RB1LB_1LC---_0LE0LD_0LB0LD_0RF0RG_0RG1RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RE0RD_0RB0RD_0LF0LG_0LG1LF_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_04 : ~halts (TM_from_str "1RB1LB_1LC0LE_0LG0LD_0LE1LF_1RA0RE_1LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_0RG0RD_0RE1RF_1LA0LE_1RG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_05 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RG0LD_1LA0LB_1RF1RC_1LD0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LG0RD_1RA0RB_1LF1LC_1RD0LE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_06 : ~halts (TM_from_str "1RB1LB_1LC1RC_---1LD_1LA1RE_1RF0LD_1LG0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_---1RD_1RA1LE_1LF0RD_1RG0LE_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA1RD_---0LE_0RF1LE_1RB0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA1LD_---0RE_0LF1RE_1LB0LG_1LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5510_08 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1LF_1RE1RD_1LF0LE_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1RF_1LE1LD_1RF0RE_---1RG_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_09 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD0RC_1LE0RF_0LE0RB_0RG---_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD0LC_1RE0LF_0RE0LB_0LG---_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD1LG_0RE0RA_1LF---_1LA1RF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD1RG_0LE0LA_1RF---_1RA1LF_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_11 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_0RF1RE_0LB0LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_0LF1LE_0RB0RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_12 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_1RF1RE_0LF1LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_1LF1LE_0RF1RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_13 : ~halts (TM_from_str "1RB1LC_1LA0LD_0RD1LG_---0RE_1RF1RE_1LA1RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_0LD1RG_---0LE_1LF1LE_1RA1LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LF_1RB0LE_1RA---_1LG0LA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RF_1LB0RE_1LA---_1RG0RA_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_15 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD0RC_0LE0LG_0RA1RE_---0RE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD0LC_0RE0RG_0LA1LE_---0LE_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_16 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LE_0LA1LD_0RG1RF_1LA0RE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD1RE_0RA1RD_0LG1LF_1RA0LE_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_17 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0LE_1LA1LG_0RF1LA_0RC1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0RE_1RA1RG_0LF1RA_0LC1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_18 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD1RE_1RE0RA_---0LF_0RB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD1LE_1LE0LA_---0RF_0LB1RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_19 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RC_1LE0LF_0LD0LA_1RG0RA_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LC_1RE0RF_0RD0RA_1LG0LA_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_20 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD---_1LE1LG_1LF0RB_0LF1RA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD---_1RE1RG_1RF0LB_0RF1LA_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_21 : ~halts (TM_from_str "1RB1LD_0RC1LG_1RD0LE_0LA0RD_1LF0RG_1RE1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_1LD0RE_0RA0LD_1RF0LG_1LE1RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_22 : ~halts (TM_from_str "1RB1LD_1LC0RB_1LE0LD_1LA1RG_0LC0LF_1RA0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1RE0RD_1RA1LG_0RC0RF_1LA0LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_23 : ~halts (TM_from_str "1RB1LD_1LC0RB_1LG1RA_1RE0LE_1LF0RA_1LA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1RG1LA_1LE0RE_1RF0LA_1RA---_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5510_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LC0RA_1LA---_0RF0RB_1RA0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RC0LA_1RA---_0LF0LB_1LA0RG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
