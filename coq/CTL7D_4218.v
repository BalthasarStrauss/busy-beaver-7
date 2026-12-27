(* CTL7D_4218.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LF_1RE1RA_1RC1RD_0LA1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RF_1LE1LA_1LC1LD_0RA1RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4218_01 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1LG_---0RE_0RD0RF_1LF1LB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1LD1RG_---0LE_0LD0LF_1RF1RB_1RB1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LB0LG_1RD1RE_1LB1RF_0RE1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_0RB0RG_1LD1LE_1RB1LF_0LE1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_0RE1RB_1LF---_0LF0LB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_0LE1LB_1RF---_0RF0RB_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_0RF0LE_0LD1RA_1LE---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_0LF0RE_0RD1LA_1RE---_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LG_1RE1LF_1RE1RB_0LA---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RG_1LE1RF_1LE1LB_0RA---_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1LB1LA_0RG1RF_0LG0LB_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_1RB1RA_0LG1LF_0RG0RB_1RF1LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0RE0LD_1RF1LA_1RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0LE0RD_1LF1RA_1LG1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1LA_1LE0RD_0LB0RA_0RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1RA_1RE0LD_0RB0LA_0LG0RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1RA0RA_1RB0LA_1RG0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_1LA0LA_1LB0RA_1LG0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_10 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA1LD_1RF0LA_---0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA1RD_1LF0RA_---0LG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LE_1RA1LD_1RF0LA_---0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RE_1LA1RD_1LF0RA_---0LG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4218_12 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LA_0LE1RE_0RG0RF_1LB1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RA_0RE1LE_0LG0LF_1RB1LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_0LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_0RA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4218_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD1LF_1RF1RE_0RG0RC_1RB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD1RF_1LF1LE_0LG0LC_1LB0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_15 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RD_1RE0LE_1RF1LG_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LA_0RD0LD_1LE0RE_1LF1RG_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_16 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LB_0RA0LG_1RF---_0RD1RF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RD0RB_0LA0RG_1LF---_0LD1LF_1RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_17 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0RD_0RE1LE_0LB1RF_0RG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0LD_0LE1RE_0RB1LF_0LG1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_18 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA1LD_1RE---_0LC1LE_1RG1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA1RD_1LE---_0RC1RE_1LG1LB_1RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_19 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_1LE1LA_1LA0RC_1LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_1RE1RA_1RA0LC_1RD1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_20 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LA0LB_0LB1RE_0RG1RF_0LG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RA0RB_0RB1LE_0LG1LF_0RG0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_21 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LG0LD_1LE0LA_1RF1LE_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RG0RD_1RE0RA_1LF1RE_1RG0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_22 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RE0LD_1RC1LC_1RG0RF_1LB1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LE0RD_1LC1RC_1LG0LF_1RB1LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_23 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LA0LD_1LC1LF_0RD1RE_1LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RA0RD_1RC1RF_0LD1LE_1RG0LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4218_24 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD1RE_1LB1LD_0RG1LF_0LB0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0RD1LE_1RB1RD_0LG1RF_0RB0RA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
