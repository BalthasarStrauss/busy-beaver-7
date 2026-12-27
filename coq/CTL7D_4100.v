(* CTL7D_4100.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4100) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RG1LD_1RA0LA_---0LF_1LC1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_0LG1RD_1LA0RA_---0RF_1RC1RF_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_01 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1LD_0RA---_0LF0RB_1LB0RF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RA1RD_0LA---_0RF0LB_1RB0LF_0LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_02 : ~halts (TM_from_str "1RB1LE_0LC1LA_1RD0RD_1LB1RD_1RF1LG_1LC1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_1LD0LD_1RB1LD_1LF1RG_1RC1LF_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_03 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LF0LD_1RE1LG_0RC0LC_1LA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1RF0RD_1LE1RG_0LC0RC_1RA0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_04 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1LA0LF_1LG0LB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1RA0RF_1RG0RB_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_05 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA0LB_0LF---_1LC0LB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA0RB_0RF---_1RC0RB_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_06 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA0LD_0LF---_1LC0LB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA0RD_0RF---_1RC0RB_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_07 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RA_1LA0LF_0LD0RB_1RC0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LA_1RA0RF_0RD0LB_1LC0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4100_08 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RA_1LB0LD_0LD0LF_1LG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LA_1RB0RD_0RD0RF_1RG1RA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_09 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RF_0LA---_1RF0LF_0RG0LE_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LF_0RA---_1LF0RF_0LG0RE_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1LA_1LE0LA_0LE0RF_1LG1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1RA_1RE0RA_0RE0LF_1RG1RF_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_11 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LD_1RE0LG_1LF0LB_0LC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RD_1LE0RG_1RF0RB_0RC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RG_1LC1RC_1LF0LC_0LA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LG_1RC1LC_1RF0RC_0RA0RC_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LA0LF_1RD1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RA0RF_1LD1LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_14 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1RF_1LA0RA_0LA1LA_0RG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1LF_1RA0LA_0RA1RA_0LG0LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_15 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1LG_0LA0RB_1LA0LG_0RF0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD1RG_0RA0LB_1RA0RG_0LF0RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_16 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA1LG_0LD0LF_---0LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA1RG_0RD0RF_---0RA_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_17 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RE_0LA---_1RF0LG_0LA1RB_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LE_0RA---_1LF0RG_0RA1LB_1RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_18 : ~halts (TM_from_str "1RB1LE_1LC0LC_1LF1LD_1RA0LB_1RE0RF_0LG0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1RF1RD_1LA0RB_1LE0LF_0RG0LD_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_19 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0RF1LG_---0LA_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0LF1RG_---0RA_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_20 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RD1LB_1LF1LB_0RG0LD_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LD1RB_1RF1RB_0LG0RD_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4100_21 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RE1LD_0LB1LA_1LF0RF_0RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LE1RD_0RB1RA_1RF0LF_0LG0RA_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_22 : ~halts (TM_from_str "1RB1LE_1LC1LE_1LB0RD_1RC1LD_1LF0LG_---1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1RB0LD_1LC1RD_1RF0RG_---1LB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_23 : ~halts (TM_from_str "1RB1LE_1LC1LE_1RB0LD_1LB1LG_0LF1RF_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1LB0RD_1RB1RG_0RF1LF_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4100_24 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LD1LB_1RE0LG_0RF---_0RC0RG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_0RD1RB_1LE0RG_0LF---_0LC0LG_0RA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
